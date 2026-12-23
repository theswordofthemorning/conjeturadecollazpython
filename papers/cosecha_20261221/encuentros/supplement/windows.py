"""Finite tests for the periodic approximation. No floating-point arithmetic."""
from collections import Counter
import csv
import sys

L = 14
X = 2**L


def require(ok, info):
    if not ok:
        raise ArithmeticError(info)


def step(x):
    return x//2 + (x % 2)*(x+1)


def example():
    old = set()
    for x in range(1,15):
        while x not in old:
            old.add(x)
            x = step(x)
    require(old == set(range(1,15)) | {17,20,26}, old)
    orbit = [15]
    for _ in range(7):
        orbit.append(step(orbit[-1]))
    require(orbit == [15,23,35,53,80,40,20,10], orbit)
    require(not old.intersection(orbit[:6]) and orbit[6] == step(13), orbit)
    require(min(orbit[:7]) == 15 and orbit[7] < 15, orbit)


def true_times():
    # Insert complete orbits in increasing order of the starting value.
    # At the first old site every future site is already in the previous set.
    old = {1,2}
    times = {}
    for x in range(2,2*X):
        trace = []
        v = x
        while v not in old:
            trace.append(v)
            require(len(trace) < 2000, (x,"trajectory exceeds check range"))
            v = step(v)
        times[x] = len(trace)
        old.update(trace)
    return times


def passes(x, n, u):
    z = x
    w = 0
    for i in range(1,n+1):
        w += z % 2
        z = step(z)
        if 3**w < 2**i:
            return False
    # Every cheaper or equally priced reverse word has length <= k.
    k = (2**n * 3**u).bit_length()-1
    stack = [(z,0,0)]
    while stack:
        y,d,p = stack.pop()
        a,b = 2**d * 3**w, 2**n * 3**p
        if a < b or (a == b and y < x):
            return False
        if d == k:
            continue
        stack.append((2*y,d+1,p))
        if p < w+u and y % 3 == 2:
            stack.append(((2*y-1)//3,d+1,p+1))
    return True


def clock_table(n, u, M, k):
    # At large representatives compare A with actual arrivals by clock k.
    # A table of the first source for each site and bounded clock suffices.
    lo = M*(k+1)
    first = {}
    for y in range(1,lo+M):
        v = y
        for _ in range(k+1):
            first.setdefault(v,y)
            v = step(v)
    result = [False]*M
    for x in range(lo,lo+M):
        z = x
        for _ in range(n):
            z = step(z)
        result[x % M] = passes(x,n,u)
        require(result[x % M] == (first[z] >= x), (n,u,x,z))
    return result


def main():
    example()
    true = true_times()
    hist = Counter(true[x] for x in range(X,2*X))
    out = csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["n","u","period","k","period_pass","window_pass",
                  "H_gt_n","H_eq_n","pass_but_H_le_n","H_gt_n_but_fail"])
    for n in range(L+1):
        u, M = 0, 1 << n
        while 3*M <= X:
            u, M = u+1, 3*M
        k = M.bit_length()-1
        table = clock_table(n,u,M,k)
        wp = gt = extra = lost = 0
        for x in range(X,2*X):
            a = passes(x,n,u)
            require(a == table[x % M], (x,n,u))
            b = true[x] > n
            wp += a
            gt += b
            extra += a and not b
            lost += b and not a
        require(wp-gt == extra-lost, (wp,gt,n))
        out.writerow([n,u,M,k,sum(table),wp,gt,hist[n],extra,lost])


if __name__ == "__main__":
    main()
