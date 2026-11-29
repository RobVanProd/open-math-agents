"""Create exact starting residues or audit a completed decimal-suffix scan."""
from pathlib import Path
import sys

START = 40000
END = 10**9
BLOCK = 10000000
MODULUS = 10**240
RADIX = 10**8

def starts(path):
    with path.open("w", encoding="ascii") as out:
        for first in range(START, END + 1, BLOCK):
            x = pow(3, first, MODULUS)
            limbs = []
            for _ in range(30):
                x, limb = divmod(x, RADIX)
                limbs.append(limb)
            print(first, min(first + BLOCK - 1, END), *limbs, file=out)

def audit(path):
    rows = sorted(tuple(map(int, line.split())) for line in path.read_text().splitlines())
    first_expected = START
    peak = (-1, None)
    for first, last, count, missing, depth, exponent in rows:
        assert first == first_expected and last == min(first + BLOCK - 1, END)
        assert count == last - first + 1 and missing == 0 and first <= exponent <= last
        suffix = str(pow(3, exponent, MODULUS)).zfill(240)
        assert suffix[::-1].index("6") == depth
        peak = max(peak, (depth, exponent))
        first_expected = last + 1
    assert first_expected == END + 1
    print(f"{END - START + 1} exponents, maximum zero-based position {peak[0]} at {peak[1]}")

if __name__ == "__main__":
    action, target = sys.argv[1:]
    {"starts": starts, "audit": audit}[action](Path(target))
