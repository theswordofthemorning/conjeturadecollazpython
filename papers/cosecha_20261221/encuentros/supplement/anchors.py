"""Check the hypotheses on all 6800 rows of anchors.csv using exact integers."""
from collections import Counter
from csv import reader
from hashlib import sha256
from pathlib import Path

BASE = Path(__file__).resolve().parent
D, PERIOD = 16, 2**16 * 9


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def rows():
    with (BASE/"anchors.csv").open(encoding="ascii", newline="") as f:
        data = reader(f)
        require(next(data) == ["residue", "shift", "start", "target", "odd"], "fields")
        table = [tuple(map(int, line)) for line in data]
    residues = [r for r, *_ in table]
    require(len(table) == 6800 and residues == sorted(set(residues)), "residues")
    # Compare with data/open16.txt in the earlier public supplement
    # at 10.5281/zenodo.25471307. The proof of the orders does not
    # use the hash or assume that checking examples implies a limit.
    special = {r for r in range(PERIOD) if r % 2**D in (39423,52223,59135)
               and r % 9 in (0,1,3,6,7)}
    require(len(special) == 15 and special.isdisjoint(residues), "special")
    all_rows = "".join(f"{r}\n" for r in sorted(special.union(residues)))
    digest = "bcf65bf23c83acc9e50fe04a650474d6118d5a001bd95553bc18c400c48d7e99"
    require(sha256(all_rows.encode("ascii")).hexdigest() == digest, "open16.txt")
    for r, t, a, Y, W in table:
        require(0 < r < PERIOD and 0 <= t <= 4 and a == r + t*PERIOD, (r,t,a))
        z, w = a, 0
        for i in range(1, D+1):
            w += z % 2
            z = step(z)
            require(3**w >= 2**i, (a,i))
        require((Y,W) == (z,w) and Y > 2 and W >= 11, (a,Y,W))
    return sorted(table, key=lambda row: row[2])


def bands(Y, top):
    hi, width = Y+1, 1
    while hi-width <= top:
        yield hi-width, hi
        hi *= 3
        width *= 2


def smaller(table):
    # Just before testing a, marked sites are exactly all forward images
    # (including the initial sites) of the positive integers below a.
    limit = 4*table[-1][2]
    low, high = bytearray(limit), set()
    top, first = 0, 1

    def marked(x):
        return low[x] if x < limit else x in high

    for _, _, a, Y, _ in table:
        for v in range(first,a):
            z = v
            while not marked(z):
                if z < limit:
                    low[z] = 1
                else:
                    high.add(z)
                if z > top:
                    top = z
                z = step(z)
        first = a
        for lo, hi in bands(Y, top):
            for z in range(lo, min(top+1,hi)):
                require(not marked(z), (a,z,lo,hi))
    return low.count(1)+len(high), top


def nearby(table):
    # Every start a <= v < 2^D (Y+1)/3^W is followed through its first 1.
    # The remaining orbit has sites 1 and 2, strictly below every band.
    npaths = nsteps = peak = 0
    for _, _, a, Y, W in table:
        last = (2**D*(Y+1)-1)//3**W
        require(a <= last <= a+3, (a,last))
        paths = []
        for v in range(a, last+1):
            npaths += 1
            z = v
            path = []
            while z != 1:
                path.append(z)
                require(len(path) <= 2000, (v,"trajectory exceeds check range"))
                z = step(z)
            nsteps += len(path)
            peak = max(peak,max(path))
            paths.append((v,path))
        intervals = list(bands(Y, max(max(path) for _,path in paths)))
        hits = [(v,i,h) for v,path in paths for i,z in enumerate(path)
                for h,(lo,hi) in enumerate(intervals) if lo <= z < hi]
        require(hits == [(a,D,0)], (a,hits))
    return npaths, nsteps, peak


def main():
    table = rows()
    print("Residues", len(table), "modulo", PERIOD)
    print("Largest representative", table[-1][2])
    print("Shift counts", sorted(Counter(t for _,t,*_ in table).items()))
    print("Smaller starts, distinct sites and maximum", *smaller(table))
    print("Nearby starts, steps and maximum", *nearby(table))
    print("All hypotheses verified")


if __name__ == "__main__":
    main()
