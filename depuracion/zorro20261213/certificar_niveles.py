"""Comprobar los 6800 enlaces y la igualdad de la lista de padres con la reducción de Lean."""
from argparse import ArgumentParser
from pathlib import Path
import json

from certificar_adelanto import INICIO, FINAL

CIERRE = """
set_option maxRecDepth 64000 in
set_option maxHeartbeats 80000000 in
theorem lista : filas.map Fila.r=QuinceMenos.pendientes := by decide +kernel

theorem todos {r : Nat} (p : r∈QuinceMenos.pendientes) :
    ∃ n H, n%589824=r ∧ H≤50 ∧ Adelanto n H := by
  rw [←lista] at p
  obtain ⟨f,v,e⟩ := List.mem_map.mp p
  rw [←e]
  exact ⟨f.n,f.H,todas f v⟩

#print axioms lista
#print axioms todos
end RamaImpar.Niveles
"""


def generar(ruta,pendientes,destino):
    datos = {r:f'  ⟨{r},{n},{m},{H},{J}⟩' for r,_,_,_,_,_,n,m,H,J,_ in
             map(json.loads,(ruta/'adelanto_niveles_20261215.jsonl').read_text().splitlines())}
    escribir_tabla(datos,pendientes,destino,'Niveles',50)


def escribir_tabla(datos,pendientes,destino,grupo,tope):
    limite = f'f.H≤{tope}'
    filas = [datos[r] for r in json.loads(pendientes.read_text())]
    assert len(set(filas))==len(datos)==len(filas)==6800
    nombres = []
    with destino.open('w') as f:
        f.write(INICIO.replace('Anticipadas',grupo).replace('f.H≤52',limite))
        for i in range(0,len(filas),40):
            nombre = f'lote{i}'
            nombres.append(nombre)
            f.write(f'def {nombre} : List Fila := [\n'+',\n'.join(filas[i:i+40])+']\n')
            f.write(f'theorem {nombre}Ok : {nombre}.all vale=true := by decide +kernel\n\n')
        f.write('def filas := '+' ++ '.join(nombres)+'\n')
        f.write('theorem prueba : filas.all vale=true := by\n')
        f.write('  simp only [filas,List.all_append,Bool.true_and,'+', '.join(b+'Ok' for b in nombres)+']\n')
        f.write(FINAL.split('end RamaImpar.')[0].replace('f.H≤52',limite))
        f.write(CIERRE.replace('Niveles',grupo).replace('H≤50',f'H≤{tope}'))


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta',type=Path,required=True)
    parser.add_argument('--pendientes',type=Path,required=True)
    parser.add_argument('--destino',type=Path,required=True)
    args = parser.parse_args()
    generar(args.ruta,args.pendientes,args.destino)
