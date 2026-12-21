"""Codex B. Inversión de F4-254 en una copia nueva, hasta J = 38."""
from pathlib import Path
from sys import argv
src,dst=map(Path,argv[1:])
p=src/'semillasCorte.cpp'
s=p.read_text()
for antes,despues in (
    ('int l,N y,Lista& f','int l,U y,Lista& f'),
    ('assert(a==(N)a);','assert(a<(U(1)<<80));'),
    ('l+i,N(a),f);','l+i,a,f);')
):
    assert s.count(antes)==1
    s=s.replace(antes,despues)
dst.mkdir()
(dst/'semillasCorte.cpp').write_text(s)
(dst/'bandasCorte.cpp').write_bytes((src/'bandasCorte.cpp').read_bytes())
texto=(src/'firmasLargas.cpp').read_text()
if 'void invertir(const Tabla&' in texto:
    inicio=texto.index('// Al anteponer varios pares')
    fin=texto.index('Firma listas(')
    texto=texto[:inicio]+texto[fin:]
    texto=texto.replace('invertir(t,j,x,w+g,w+g,0,y,f[l]);','t.invertir(j,x,w+g,w+g,0,y,f[l]);')
assert texto.count('t.invertir(j,x,w+g,w+g,0,y,f[l]);')==1
(dst/'firmasLargas.cpp').write_text(texto)
