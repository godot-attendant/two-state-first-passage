"""Reproduce both counterexamples and stress-test the formulas using the standard library.

The first computation solves the *unnormalized* two-jump equation in Q[[s]]/(s^5).
The formulas being tested enter only in closed_form(). No Lean project is required.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from math import factorial, isqrt


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def series(rates, levels=1):
    """Return S²/A and K/A from the first four physical-time cumulants."""
    u, v, w, z = map(Q, rates)
    r1, r2 = u + w, v + z
    U, R, V = u * v, u * z + w * v, w * z
    if min(u, v, w, z) <= 0 or U <= V or levels < 1:
        raise ValueError("Expected positive rates, positive drift and a positive target.")
    # (s+r1)(s+r2) M = U + R M + V M². At s = 0 choose the root 1.
    coeff = [Q(1)]
    pivot = r1 * r2 - R - 2 * V
    require(pivot == U - V, "The implicit derivative must be positive.")
    for n in range(1, 5):
        cross = sum(coeff[i] * coeff[n - i] for i in range(1, n))
        prior = (r1 + r2) * coeff[n - 1] + (coeff[n - 2] if n >= 2 else 0)
        coeff.append((V * cross - prior) / pivot)

    def multiply(left, right):
        return [sum(left[i] * right[n-i] for i in range(n+1)) for n in range(5)]

    # Compute M^levels before taking its logarithm, to test threshold scaling.
    unit = [Q(1)] + [Q(0)] * 4
    transform = unit
    for _ in range(levels):
        transform = multiply(transform, coeff)
    delta = [a - b for a, b in zip(unit, transform)]
    power = unit
    log_series = [Q(0)] * 5
    for j in range(1, 5):
        power = multiply(power, delta)
        log_series = [a + b/j for a, b in zip(log_series, power)]
    mean, var, third, fourth = [
        (-1)**(j+1) * factorial(j) * log_series[j] for j in range(1, 5)
    ]
    require(mean == levels * (r1 + r2) / (U - V), "Wrong mean")
    require(var > 0 and third > 0, "Nonpositive variance or skewness")
    return levels * third**2 / var**3, levels * fourth / var**2


def closed_form(rates):
    u, v, w, z = map(Q, rates)
    U, V = u * v, w * z
    c = (U + V) / (U - V)
    y = 1 / (c - 2*(U - V)/(u + v + w + z)**2)
    return y*(3*c-y)**2, 3*c + 6*(2*c**2-1)*y - 3*c*y**2


def thresholds():
    with localcontext() as ctx:
        ctx.prec = 60
        for symbol, x in [("S", 1/Decimal(3).sqrt()), ("K", (Decimal(2).sqrt()-1).sqrt())]:
            value = 2*((1+x)/(1-x)).ln()
            print(f"A_{symbol} = {value:.20f} (rounded)")

        lo, hi = Decimal(0), Decimal(1)
        for _ in range(190):
            r = (lo+hi)/2
            if r**4 - 12*r**3 - 18*r**2 - 12*r + 9 > 0:
                lo = r
            else:
                hi = r
        for symbol, x in [("S", ((lo+hi)/2).sqrt()), ("K", 1/Decimal(2).sqrt())]:
            value = 2*((1+x)/(1-x)).ln()
            print(f"Lower {symbol} crossover = {value:.20f} (rounded)")


def recover(c, f, g):
    """Use the quadratic to find rational candidates and the cubic to select one."""
    vertex = 2*c - 1/c
    maximum = 3*c*(1 + vertex**2)
    disc = (maximum - g)/(3*c)
    delta = Q(isqrt(disc.numerator), isqrt(disc.denominator))
    require(delta**2 == disc, "Expected rational candidate separation")
    roots = {vertex-delta, vertex+delta}
    matches = [y for y in roots if 1/c < y < 2 and y*(3*c-y)**2 == f]
    require(len(matches) == 1, "Inverse problem did not have a unique solution")
    return matches[0]


def stopped_paths():
    """Test the two-sided error bound by summing one jump at a time.

    Rates (2, 2, 1, 1) have exit rate 3, beta=2, U=4, R=4 and V=1.
    We choose rational M=m² and solve for s=m+2/m-3, allowing both signs.
    """
    for m in (Q(4, 5), Q(1), Q(5, 4)):
        s = m + 2/m - 3
        step = 1/(3+s)
        d = 8*step**2
        require(0 < d < 1, "Invalid geometric factor")
        for k in (1, 2, 7):
            live = {0: Q(1)}
            total = Q(0)
            for n in range(65):
                error = m**(2*k) - total
                require(0 <= error <= 2**k*d**n, f"Failed at {k=}, {n=}, {s=}")
                if n == 64:
                    break
                # Values in live are weighted paths yet to reach k.
                for moves in (((0, 2), (-1, 1)), ((1, 2), (0, 1))):
                    updated = {}
                    for j, value in live.items():
                        for change, rate in moves:
                            weight = value * rate * step
                            level = j + change
                            if level == k:
                                total += weight
                            else:
                                updated[level] = updated.get(level, 0) + weight
                    live = updated
    print("Single-jump path sums passed for s = 3/10, 0, -3/20 and budgets 0 through 64.")


def main():
    thresholds()
    for idx, name, p, u, expected in [
        (0, "S^2/A", 4, 6, Q(517277448486, 37242973104875)),
        (1, "K/A", 5, 8, Q(1220740, 46641747)),
    ]:
        base, witness = (p, p, 1, 1), (u, Q(p*p, u), 1, 1)
        require(witness[0] * witness[1] == p*p, "Affinity changed")
        a, b = series(base), series(witness)
        require(a == closed_form(base) and b == closed_form(witness), "Series mismatch")
        gap = b[idx] - a[idx]
        require(gap == expected > 0, "Incorrect gap")
        print(f"\nA = log({p*p}), statistic {name}")
        for row, val in [(base, a[idx]), (witness, b[idx])]:
            print(f"  ({', '.join(map(str, row))})   {val}  ~ {float(val):.12f}")
        print(f"  exact increase: {gap}")

    count = 0
    for u, v, w, z in product(range(1, 6), repeat=4):
        if u*v <= w*z:
            continue
        rates = (u, v, w, z)
        ratios = series(rates)
        c = Q(u*v + w*z, u*v - w*z)
        y = recover(c, *ratios)
        require(1/y == c - Q(2*(u*v-w*z), sum(rates)**2), "Wrong recovered variance")
        for actual in (
            closed_form(rates), series(rates, 2), series(rates, 7),
            series(tuple(Q(7, 3)*x for x in rates)), series((v, u, z, w)),
        ):
            require(actual == ratios, f"Mismatch at {rates}")
        count += 1
    require(count == 288, "Unexpected size of the exact test set")
    print(f"\n{count} integer rate quadruples passed all exact checks.")
    print("Targets: 1, 2, 7 cycles. Also checked global rescaling and site interchange.")
    print("Recovered all 288 variances from the two normalized statistics and the bias.")
    stopped_paths()


if __name__ == "__main__":
    main()
