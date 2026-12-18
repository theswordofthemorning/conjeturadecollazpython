"""Regenera los certificados Lean desde las tres tablas públicas al laboratorio.
No accede a otro repositorio. Con --comprobar compara byte por byte.
"""
from pathlib import Path
from argparse import ArgumentParser
from fractions import Fraction
import hashlib

BASE = Path(__file__).resolve().parents[1]
RAIZ = BASE.parent


def paso(z, d):
    return (4*z-1, (z+1)/4, (3*z+1)/4, (4*z-1)/3, 2*z/3,
            3*z/2, 2*z, 3*z, z/2, z/3)[int(d)]


def ruta(a, b, lista, final, m, r):
    p, q = Fraction(b), Fraction(a+b)
    nodos = []
    consultas = 0
    for d in lista:
        s, t = paso(p, d), paso(q, d)
        if s.denominator != 1 or t.denominator != 1 or not 0 < s < t:
            raise ValueError((a, b, p, q, d))
        if int(d) >= 6:
            consultas += 1
            if min(p, s) % m != r or min(q, t) % m != r:
                raise ValueError("Consulta fuera de clase")
        nodos.append((int(t-s), int(s)))
        p, q = s, t
    if nodos[-1] != (2*a, 2*b-final):
        raise ValueError("Extremo incorrecto")
    return nodos[:-1], consultas


def tabla(nombre, archivo, d, base, ramo, m, r):
    hojas = {}
    con = 0
    largo = 0
    lean = [f'namespace {nombre}']
    for line in (RAIZ / (archivo+'.txt')).read_text().splitlines():
        a, b, palabra = line.split()
        a, b = int(a), int(b)
        if not 0 < b <= a or (a, b) in hojas:
            raise ValueError(line)
        nd, u = ruta(a, b, palabra, d, m, r)
        con += u
        largo += len(palabra)
        teorema = f'via_{a}_{b}'
        hojas[a, b] = teorema
        lean.extend([f'theorem {teorema} (hc : Ley C) (hs : Fila C {m} {r}) : Hoja C {d} {a} {b} :=',
            f'  cert hc (by decide) hs (by decide) {nd} (by decide +kernel)'])

    def arbol(a, b):
        if (a, b) in hojas:
            return '('+hojas.pop((a, b))+' hc hs)'
        if a >= limite:
            raise ValueError(f'Rama ausente {a} {b}')
        return f'(parte (C := C) (a := {a}) (b := {b}) (d := {d}) {arbol(2*a,b)} {arbol(2*a,b+a)})'

    limite = max(a for a,b in hojas)
    print(archivo, 'hojas', len(hojas), 'pasos', largo, 'consultas', con)
    if ramo is not None:
        lean.append(f'theorem completa (hc : Ley C) (hs : Fila C {m} {r}) : Fila C {base} {ramo} :=')
        lean.append('  '+arbol(base, ramo))
    else:
        lean.extend([f'theorem completa (hc : Ley C) (hs : Fila C {m} {r}) :',
                    f'    Casi (fun n => C (n+1)) (fun n => C (2*(n+1)-{d})) := by',
                    f'  apply tabla (by decide : 0 < {base})','  intro b hb hu', '  interval_cases b'])
        for b in range(1,base+1):
            lean.append(f'  · exact {arbol(base,b)}')

    if hojas:
        raise ValueError('Hojas sin uso')
    lean.extend(['#print axioms completa',f'end {nombre}'])
    return lean


def generar():
    lean = ['import Rutas','import Mathlib.Tactic.IntervalCases', '/- Archivo generado mediante control/tablas.py. -/',
        'namespace Auditoria.Rutas','variable {C : ℕ → ℝ}',
        'set_option maxHeartbeats 8000000','set_option maxRecDepth 8192']
    lean += tabla('Puente', 'puente_lazos_20261217', 0, 12, 11, 24, 19)
    lean += tabla('Par', 'banda_once_20261215', 0, 12, None, 12, 11)
    lean += tabla('Impar', 'dos_hijas_20261215', 1, 36, None, 12, 11)
    lean.append('''theorem transporte_19 (hc : Ley C) (hs : Fila C 24 19) :
    Casi (fun n => C (n+1)) (fun n => C (n/2+1)) :=
  let h := Puente.completa hc hs
  hijas (Par.completa hc h) (Impar.completa hc h)
#print axioms transporte_19
end Auditoria.Rutas
''')
    return '\n'.join(lean).encode()


if __name__ == '__main__':
    arg = ArgumentParser(description=__doc__)
    arg.add_argument('--comprobar', action='store_true')
    arg.add_argument('--salida', type=Path, required=True)
    opt = arg.parse_args()
    datos = generar()
    if opt.comprobar:
        if datos != opt.salida.read_bytes():
            raise ValueError("Diferencia con las tablas indicadas")
    else:
        opt.salida.write_bytes(datos)
    print('Tablas.lean', len(datos), 'bytes', hashlib.sha256(datos).hexdigest())
