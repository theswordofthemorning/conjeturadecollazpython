"""Rehacer los certificados individuales de las consultas de entrada."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar
from inicioDesdeCero import leer


def main(args):
    destino = args.destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip())
    for fuente in [*BASE[:3], FASE/'lean'/'AvisoPrevio.lean']:
        print(compilar(fuente, destino, entorno), flush=True)
    avisos = leer(args.evidencia/'avisos.csv')
    activos = [(a['binario'], a['emision']) for a in avisos if a['modo']]
    socios = leer(args.evidencia/'sociosMinimos.csv')
    assert len(avisos) == 1360 and len(activos) == 362 and len(socios) == 151
    assert sum(a['tritos'] == 0 for a in socios) == 130
    filas = []
    for a in socios:
        j, d = a['j'], a['d']
        b, e = divmod(a['paso_origen'], 2**j)
        c, f = divmod(a['paso_socio'], 2**d)
        assert not e and not f and b > 0 and c > 0
        filas.append((j, d, a['origen'], a['socio'], b, c))
    for nombre, cab, datos, tipo, condicion in (
            ('Avisos', 'abbrev F := Nat × Nat', activos, 'activo',
             '''def activo (a : F) := let x:=a.1
  let j:=a.2
  let z:=iterar j x
  let c:=3^peso j x * 2^(16-j)
  decide (j<16 ∧ ((1<z ∧ z<2*x+1 ∧ c≤2*65536) ∨
    (2<z ∧ z%3=2 ∧ z<3*x+2 ∧ c%3=0 ∧ c≤3*65536)))
theorem lectura (x j : Nat) (h : activo (x,j) = true) : j<16 ∧ aviso x j := by
  simpa only [activo,aviso,decide_eq_true_eq] using h
#print axioms lectura'''),
            ('Visitas', 'abbrev F := Nat × Nat × Nat × Nat × Nat × Nat',
             filas, 'vale', '')):
        for inicio in range(0, len(datos), 50):
            bloque = f'Comprueba{nombre}{inicio//50:02}'
            lineas = ',\n'.join('  '+str(v) for v in datos[inicio:inicio+50])
            ruta = destino/(bloque+'.lean')
            ruta.write_text(f'''import AvisoPrevio
namespace {bloque}
open Salidas Reinicios AvisoPrevio
set_option maxHeartbeats 0
set_option maxRecDepth 100000
{cab}
{condicion}
def fichas : List F := [
{lineas}]
theorem calculo : fichas.all {tipo} = true := by decide +kernel
#print axioms calculo
end {bloque}
''', encoding='utf-8')
            r = compilar(ruta, destino, entorno)
            assert 'does not depend on any axioms' in r.splitlines()[-1]
            print(r, flush=True)
    print(f'{len(activos)} avisos, {len(filas)} socios')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--evidencia', type=Path, required=True)
    main(p.parse_args())
