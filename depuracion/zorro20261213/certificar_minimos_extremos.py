"""Generar una fila de Lean por cada clase de primera aparición a ambos lados."""
from argparse import ArgumentParser
import json
from pathlib import Path

from verificar_bloques import avanza


def generar(ruta, destino):
    filas = []
    for _, c, H, n, m, _, _, a, b in map(json.loads, (ruta/'minimos_extremos_20261215.jsonl').read_text().splitlines()):
        if not a or not b:
            continue
        h = H-2
        assert 9*m-8*n == c and 0 < n < 9 << H
        n %= 9 << h
        m = (8*n+c)//9
        x, w = avanza(n, h)
        y, p = avanza(m, h+3)
        assert 3*min(x, y)+2 == max(x, y)
        B = h+2-min(w+2, p)
        K = 0
        while 2**(K+1)*3**B >= 3**(K+1):
            K += 1
        k = (-(x+1)*pow(3, -w-2, 1 << K))%(1 << K)
        filas.append(f'⟨{n},{m},{h},{K},{k}⟩')
    assert len(set(filas)) == len(filas) == 30
    texto = ['import AlternasExtremas', 'namespace RamaImpar.Extremos',
             'set_option maxRecDepth 60000', 'set_option maxHeartbeats 370000000']
    for i, fila in enumerate(filas):
        texto.extend([f'def f{i} : Fila := {fila}',
                      f'theorem v{i} : (revisa f{i} && otra f{i})=true := by decide +kernel'])
    texto.extend(['def treinta : List Fila := ['+','.join(f'f{i}' for i in range(30))+']',
                  'theorem validas : treinta.all (fun f => revisa f && otra f)=true := by',
                  '  simp only [treinta,List.all_cons,List.all_nil,Bool.and_true,'+
                  ','.join(f'v{i}' for i in range(30))+']',
                  '''theorem cualquierPlazo {f : Fila} (l : f ∈ treinta) (a : Nat) :
    ∃ t, ∀ i, Forzada (N f (t+2^(a+2)*i)) (M f (t+2^(a+2)*i)) (f.h+a+2) := by
  obtain ⟨t,c⟩ := realiza f a
  have v := List.all_eq_true.mp validas _ l
  simp only [Bool.and_eq_true] at v
  exact ⟨t,fun i => fecha v.1 (c i)⟩

theorem diez : (treinta.filter plena).length=10 := by decide +kernel

#print axioms diez
#print axioms validas
#print axioms cualquierPlazo
end RamaImpar.Extremos'''])
    destino.write_text('\n'.join(texto)+'\n')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', required=True, type=Path)
    parser.add_argument('--destino', required=True, type=Path)
    args = parser.parse_args()
    generar(args.ruta, args.destino)
