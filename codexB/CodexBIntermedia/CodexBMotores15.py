"""Codex B. Lectura completa desde peso 16 y exportación de las dos bibliotecas locales."""
from pathlib import Path
from sys import argv

base = Path(argv[1])
p = (base/'CodexBQuince.cpp').read_text()
a = 'K[w]=(w>=256?1:min(k,max(10,w-58)));'
b = 'K[w]=(w>=256?1:k);'
assert p.count(a) == 1 and p.count('#ifdef SOLO_MEMORIA') == 1
with Path('motor.hpp').open('x') as f:
    f.write(p.split('#ifdef SOLO_MEMORIA')[0].replace(a, b))
q = (base/'CodexBFisica15.cpp').read_text()
assert q.count('int calcular(int argc') == 1
with Path('inversion.hpp').open('x') as f:
    f.write(q.split('int calcular(int argc')[0] + '\n}\n')
