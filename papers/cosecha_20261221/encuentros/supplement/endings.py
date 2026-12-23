"""Construct the adjusted ending and its all-odd visitor for small weights."""
import csv
from fractions import Fraction
import sys


def require(condition, args):
    if not condition:
        raise ArithmeticError(args)


def shortest(max_weight):
    # Each level contains every path to 2 of the specified length
    # for the minus map, listed in forward word order within a path.
    level = [(2, 0, "")]
    found = {}
    for depth in range(6*max_weight+1):
        for t,k,word in level:
            if not 1 <= k <= max_weight:
                continue
            if k not in found:
                found[k] = depth,t,word
            elif found[k][0] == depth and t < found[k][1]:
                found[k] = depth,t,word
        if len(found) == max_weight:
            return found
        children = []
        for t,k,word in level:
            children.append((2*t,k,"0"+word))
            if t % 3 == 1:
                children.append(((2*t+1)//3,k+1,"1"+word))
        level = children
    raise ArithmeticError("missing path")


def follow(t, word, sign):
    for bit in word:
        require(t % 2 == int(bit), (t,word))
        t = t//2 if bit == "0" else (3*t+sign)//2
    return t


def binary_class(word):
    # Append parity decisions, toggling the next bit with the
    # corresponding power of two as necessary.
    t = 0
    for i,bit in enumerate(word):
        v = follow(t,word[:i],1)
        if v % 2 != int(bit):
            t += 2**i
    return t


def adjusted(k, route):
    depth,t,word = route
    require(depth == len(word) and word.count("1") == k, route)
    require(t % 2 and follow(t,word,-1) == 2, route)
    require(follow(-t,word,1) == -2, route)
    a = 0
    while 3**(k+a) < 2**(depth+a):
        a += 1
    sigma = "1"*a+word
    length,u = len(sigma),k+a
    gain = Fraction(3**u, 2**length)
    require(1 <= gain < Fraction(3,2), gain)
    # Prescribe one further even bit. Every positive lift gives a legal
    # ending and a visitor to V/2. The first-meeting condition requires
    # the other arguments in the paper and is not imposed by the ending.
    Z = binary_class(sigma+"0")
    for z in (Z, Z+2**(length+1)):
        V = follow(z,sigma,1)
        require(z > 0 and V % 2 == 0 and (V+2) % 3**k == 0, (z,V))
        y = (V//2+1)*2**k//3**k-1
        require(0 < y and follow(y,"1"*k,1) == V//2, (y,V))
        if z == Z:
            sample = V,y
    return k,depth,t,word,a,sigma,str(gain),Z,*sample


def main():
    out = csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["k","depth","t","minus_word","a","sigma","gain","Z","V","y"])
    for k,data in sorted(shortest(16).items()):
        out.writerow(adjusted(k,data))


if __name__ == "__main__":
    main()
