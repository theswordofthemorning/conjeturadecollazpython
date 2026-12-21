"""Codex B. Pasar las dos tablas de enteros a los datos de Lean."""
from csv import reader
from argparse import ArgumentParser
from pathlib import Path


def datos(p):
    with p.open() as f:
        a = reader(f)
        next(a)
        return [tuple(map(int,r)) for r in a]


def generar(c,salida):
    filas = datos(c/'CodexBColumnas9.csv')
    visitas = datos(c/'CodexBTestigos9.csv')
    arbol = []
    assert len(filas)==28 and len(visitas)==252
    for j,_,q,p,_,_,b,t,_,_ in filas:
        v = []
        for i,r,a,u,f,y,dy,d,_ in visitas:
            if (j,p,b,t)==(i,r,a,u):
                assert dy%2**d==0 and len(v)==f%9
                v.append(f'⟨{y},{d},{dy//2**d}⟩')
        assert len(v)==9
        arbol.append(f'  ⟨{j},{q},{p},{b},{t},['+','.join(v)+']⟩')
    s = """import CodexBNueve

/- Codex B. Generado por CodexBGenerar9.py a partir de las dos tablas.
   En cada fila, los nueve visitantes están en orden 0,1,...,8. -/
namespace CodexBNueve
open Salidas Reinicios
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def tabla : List Columna := [
""" + ',\n'.join(arbol) + """]

theorem completa : tabla.all correcta=true ∧ tabla.length=28 ∧
    (tabla.filter (fun c => c.j==0)).length=9 ∧
    (tabla.filter (fun c => c.j==1 && c.r%3==0)).length=11 := by
  decide +kernel

theorem todas {c : Columna} (h : c ∈ tabla) (t m : Nat) :
    nueve (origen c t) (c.j+m) c.q :=
  prolonga (certificado (List.all_eq_true.mp completa.1 c h) t) m

theorem once {c : Columna} (h : c ∈ tabla) (p : c.r%3=0) (j : c.j=1) (t : Nat) :
    (∃ y d, 0<y ∧ y<origen c t ∧ iterar d y=iterar 1 (origen c t)) ∧
    (∀ y d, y<origen c t → iterar d y≠origen c t) :=
  exacta (List.all_eq_true.mp completa.1 c h) p j t

#print axioms completa
#print axioms todas
#print axioms once
end CodexBNueve
"""
    with salida.open('x') as f:
        f.write(s)


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('datos',type=Path)
    ap.add_argument('fuente_nueva',type=Path)
    if not __debug__:
        ap.error('Se necesitan comprobaciones.')
    a = ap.parse_args()
    generar(a.datos,a.fuente_nueva)
