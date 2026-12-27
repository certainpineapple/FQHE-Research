"""Nine-electron degree 76 only. Integer linear combinations from Jain37_lower10."""
from pathlib import Path
import numpy as np
import verify as v

if not __debug__:
    raise RuntimeError("Run without -O.")
here = Path(__file__).resolve().parent


def check():
    assert v.P == 65521
    P = np.array([[int(a) for a in s.split(",")]
                  for s in (here / "columns76.csv").read_text("ascii").splitlines()], object)
    ids = P[:, 0].astype(int)
    X = P[:, 1:]
    operators = v.ops(9, 76)
    assert X.shape == (len(ids), 12)
    assert len(set(ids)) == len(ids) and min(ids) >= 0 and max(ids) < len(operators)
    operators = [operators[j] for j in ids]
    # d/dZ acts on each formal row z^(d+r) d_z^r separately.
    by_row = {}
    for op, coef in zip(operators, X):
        for i, (d, r) in enumerate(op):
            if d + r == 0 or (d-1, r) in op:
                continue
            nxt = tuple(sorted(op[:i] + ((d-1, r),) + op[i+1:]))
            sign = (-1)**(i-nxt.index((d-1, r)))
            by_row[nxt] = by_row.get(nxt, 0) + sign*(d+r)*coef
    assert all(not np.any(c) for c in by_row.values())
    # Any omitted tag fails a universal prefix bound or is irrelevant.
    tags = [a for a in v.configurations(9, 76, 76)
            if all(sum(a[:i]) >= v.low(i) for i in range(1, 9))
            and (a[2] == 2 or sum(a[:7]) < 40 or sum(a[:8]) < 57)]
    piv = np.loadtxt(here / "rows76.csv", dtype=int, delimiter=",").tolist()
    assert len(piv) == 12 and len(tags) == 1938
    assert all(len(a) == 9 and min(a) >= 0 and sum(a) == 76
               and all(i < j for i, j in zip(a, a[1:])) for a in piv)
    A = v.exact(9, piv+tags, operators) @ X
    assert not np.any(A[12:])
    assert len(v.piv((A[:12] % v.P).astype(np.int64))) == 12
    print("degree 76, translation invariant, %d excluded rows checked over Z, rank >= 12 mod %d"
          % (len(tags), v.P), flush=True)


if __name__ == "__main__":
    check()
