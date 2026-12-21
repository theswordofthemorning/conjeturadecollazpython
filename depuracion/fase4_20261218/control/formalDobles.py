"""Reproducir los argumentos generales y las diecisiete filas de doble visita."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar
from inicioDesdeCero import leer


def modulo(filas):
    texto = '''import RelojDoble

namespace FamiliasDobles
open Salidas Reinicios UnSigno
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
'''
    for f in filas:
        r, t, j, w, resto, _, x, z, p, d, y, s, e, v = f.values()
        assert x == r+589824*t and resto == z % 3
        texto += f'''
theorem padre{r} (q : Nat) :
    let X:={x}+2^{j}*q
    let Z:=iterar {j} X
    Z%3={resto} ∧ X≤Z ∧ visita X (izquierda Z) ∧ visita X (derecha Z) := by
  have a : 3^peso {j} {x}=3*3^{w-1} := by decide +kernel
  have b : iterar {j} {x}={z} := by decide +kernel
  have g : 2^{j}≤3*3^{w-1} := by decide +kernel
  refine ⟨?_,?_,RelojDoble.dos (c:=3^{w-1}) (y:={y}) (d:={d}) (a:=3^{w-1-p})
    (t:={v}) (e:={e}) (b:=3^{w+1-s}) a
    (by decide +kernel) (by decide +kernel) q⟩
  · rw [(DosCierres.filas a q).1,b,Nat.mul_assoc]
    omega
  · rw [(DosCierres.filas a q).1,b]
    have := Nat.mul_le_mul_right q g
    omega

#print axioms padre{r}
'''
    return texto+'\nend FamiliasDobles\n'


def verificar(op):
    destino = op.destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    nombres = ['UnSigno', 'FranjaPalabras', 'IntervaloVisita', 'UltimoImpar',
               'PrecioLibre', 'FinDeRacha', 'BandasLibres', 'DosCierres',
               'ReflejoUnos', 'RelojDoble', 'MinimoAbierto', 'Diadica',
               'VentanaBandas', 'PrecioNatural', 'PlazoSigno']
    for ruta in [*BASE, *(FASE/'lean'/(k+'.lean') for k in nombres)]:
        print(compilar(ruta, destino, entorno), flush=True)
    filas = leer(op.entrada)
    assert len(filas) == 17 and len(set(f['padre'] for f in filas)) == 17
    p = destino/'FamiliasDobles.lean'
    p.write_text(modulo(filas), encoding='utf-8')
    res = compilar(p, destino, entorno)
    assert res.count('depends on axioms') == len(filas)
    print(res, flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--entrada', type=Path, required=True)
    verificar(p.parse_args())
