"""Codex B. Parametrizar las copias de los controles de 23 en una carpeta local."""
from pathlib import Path
from sys import argv

p = Path(argv[1])
hasta = int(argv[2])
assert hasta in [49, 389]


def adaptar(f, g, cambios):
    s = (p/f).read_text()
    for a, b, n in cambios:
        assert s.count(a) == n, (f, a, s.count(a), n)
        s = s.replace(a, b)
    with (p/g).open('x') as q:
        q.write(s)


with (p/'cifras.py').open('x') as f:
    f.write(Path(__file__).resolve().with_name('CodexBCifras.py').read_text())
adaptar('CodexBRapida.py', 'plena.py', [
    ('from repartirRamas import', 'from cifras import', 1),
    ('        n=self.tabla_de(k)[z]', '        if k == 1:\n            return (2902 if z % 3 == 2 else 0)\n        n=self.tabla_de(k)[z]', 1),
    ('        for n, x in sorted(lista):', f'        for n, x in sorted(lista):\n            if n > {hasta}:\n                continue', 1),
    ('            if n <= j:', f'            if n <= j or n > {hasta}:', 1)])
adaptar('CodexBRepaso.cpp', 'visitas.cpp', [
    ('    preparar(stoi(argv[4]));', '''    preparar(stoi(argv[4]));
    for(int w=11;w<256;++w){
        cifras[w]=min(w,stoi(argv[4]));
        modulo[w]=tres[cifras[w]];
    }''', 1),
    ('            if(retirado(x,n))continue;', f'            if(n>{hasta}||retirado(x,n))continue;', 1),
    ('if(r%65536!=h||n<=fecha||retirado(x,n+1))',f'if(n>{hasta}||r%65536!=h||n<=fecha||retirado(x,n+1))',1)])
