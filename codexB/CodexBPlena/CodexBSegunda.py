"""Codex B. Alinear con las firmas de 23, incluyendo sus prefijos sin saldo."""
from pathlib import Path
from sys import argv

d, anterior, salida = [Path(v) for v in argv[1:]]
s = {}
with (d/'prefijos').open() as f:
    for l in f:
        x, *resto = map(int, l.split())
        assert x not in s and len(resto) == 3
        s[x] = resto
with (anterior/'claves').open() as f, (salida/'prefijos').open('w') as g:
    for l in f:
        x, k = map(int, l.split())
        v = s.pop(x, (0, 0, 0))
        print(x, *v, file=g)
assert not s
for t, p in [('claves', anterior), ('mixtas.csv', d)]:
    (salida/t).symlink_to((p/t).resolve())
