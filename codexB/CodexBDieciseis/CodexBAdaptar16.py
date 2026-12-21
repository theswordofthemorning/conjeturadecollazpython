"""Codex B. Preparar la coordenada normalizada de 16 en una carpeta local."""
from pathlib import Path
from sys import argv

s = Path(argv[1]).read_text()
s = s[:s.index('struct Fila {')]
for a, b, n in [
        ('sensibles[16]', 'sensibles[17]', 1),
        ('assert((k==14||k==15) && inicio==13);', 'assert(k==16 && inicio==14);', 1),
        ('min(k,max(10,w-58))', 'min(k,max(w,10))', 1),
        ('kmax==15', 'kmax==16', 1),
        ('tres[14]', 'tres[15]', 1),
        ('corte[15]', 'corte[16]', 5),
        ('if(k==15)', 'if(k==16)', 1),
        ('K[w+1]!=15', 'K[w+1]!=16', 1)]:
    assert s.count(a) == n, (a, s.count(a), n)
    s = s.replace(a, b)
s = s.replace('Los contadores son exactos y se almacenan en base 2^64.','La forma de contar se elige en el programa que incluye esta cabecera.')
with Path('quince16.hpp').open('x') as f:
    f.write(s + '\n}\n')
