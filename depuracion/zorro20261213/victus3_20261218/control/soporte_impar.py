"""Genera la prueba de las once listas de restos, incluidas sus exclusiones."""
from argparse import ArgumentParser
from collections import Counter
from csv import reader
from pathlib import Path

from fecha_impar import fecha, palabra, v2


def prueba(x, d, n, k, h, filas):
    def rama(a, paso):
        compatibles = False
        for mod, r, l, b in filas:
            if paso%mod == 0:
                if a%mod == r:
                    m = l*a+b
                    assert m.denominator==1
                    g, y = palabra(m.numerator,d+1+v3(mod))
                    assert y == palabra(a,d+1)[1]
                    return f'(.cubre {sum(g)} {m.numerator})'
            elif (a-r)%3**v3(paso)==0:
                compatibles = True
        if not compatibles:
            return '.vacio'
        return '(.ramas '+' '.join(rama(a+paso*t,3*paso) for t in range(3))+')'
    return rama(n,k)


def v3(n):
    v = 0
    while n%3==0:
        n //= 3
        v += 1
    return v


def preparar(padres, soporte, destino):
    from fractions import Fraction
    tipos = {}
    with soporte.open() as f:
        filas = reader(f)
        next(filas)
        for x,d,r,q,i,l,b,_ in filas:
            x,d,r,q,i = map(int,(x,d,r,q,i))
            tipos.setdefault((x,d,r),[]).append((3**(q+2),x+9*i,Fraction(l),Fraction(b)))
    grupos = Counter()
    for l in padres.read_text().splitlines():
        a = int(l.split()[0])
        d = fecha(a)
        g = palabra(a,d+1)[0]
        grupos[a%9,g,a%(18*2**sum(g))] += 1
    texto = [CABECERA]
    nombres = {}
    for j,(tipo,filas) in enumerate(tipos.items()):
        nombres[tipo] = f'rs{j}'
        restos = ','.join(f'({m},{r})' for m,r,*_ in filas)
        texto.append(f'def rs{j} : Restos := [{restos}]')
    usos = ['def serie (f : Ficha) : Restos := match f.n with']
    cierres = []
    for j,(x,g,n) in enumerate(sorted(grupos)):
        d,h = len(g)-1,sum(g)
        k = 18*2**h
        r = min(v2(n+1),d+1) if x in (0,6) and d>=4 else 0
        tipo = (x,d,r)
        arbol = prueba(x,d,n,k,h,tipos[tipo])
        rs = nombres[tipo]
        usos.append(f'  | {n} => {rs}')
        texto.append(f'def a{j} : Arbol := {arbol}')
        texto.append(f'theorem c{j} : control {rs} {d} {h} a{j} {n} {k}=true := by decide +kernel')
        cierres.append(f'  · exact exacto c{j} u')
    usos.append('  | _ => []')
    texto.extend(usos)
    texto.append('''
theorem ramas {f : Ficha} (hf : f ∈ tabla) (u : Nat) :
    Cita (f.n+f.k*u) f.d ↔ En (serie f) (f.n+f.k*u) := by
  simp only [tabla,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with '''+'|'.join(['rfl']*len(cierres)))
    texto.extend(cierres)
    texto.append(CIERRE)
    destino.write_text('\n'.join(texto))


CABECERA = """import MuestraImpar
import SoporteImpar
namespace TodasImpares
open QuinceMenos MuestraImpar ReglaImpar FechaImpar SoporteImpar
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
"""

CIERRE = """
theorem todas {a : Nat} (ha : a ∈ pendientes) :
    ∃ f ∈ tabla, sirve a f=true ∧ ∀ t,
      (Cita (a+589824*t) (primera a) ↔ En (serie f) (a+589824*t)) := by
  obtain ⟨f,hf,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp cubiertas a ha)
  refine ⟨f,hf,e,?_⟩
  simp only [sirve,decide_eq_true_eq] at e
  have ok := List.all_eq_true.mp fichas f hf
  simp only [verificar,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro t
  have u := ramas hf (a/f.k+f.e*t)
  rw [Nat.mul_add f.k,← Nat.mul_assoc f.k f.e t,
      ← Nat.add_assoc, ← ok.2.1, ← e.1, Nat.mod_add_div, ← e.2.1] at u
  exact u

end TodasImpares
#print axioms TodasImpares.ramas
#print axioms TodasImpares.todas
"""


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--padres', type=Path, required=True)
    p.add_argument('--soporte', type=Path, required=True)
    p.add_argument('--destino', type=Path, required=True)
    opciones = p.parse_args()
    preparar(opciones.padres,opciones.soporte,opciones.destino)
