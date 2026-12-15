"""Ampliar las filas ya certificadas con las rachas de uno a tres impares."""
from argparse import ArgumentParser
from pathlib import Path


def generar(destino):
    texto = ['import FilasPIP', 'import TerceraEntradaPIP', 'namespace RamaImpar.PIP',
             'open Salidas Reinicios', 'set_option maxRecDepth 60000', 'set_option maxHeartbeats 270000000']
    lotes = [f'paso{i}' for i in range(0, 1544, 16)]
    for nombre in lotes:
        texto.append(f'theorem {nombre}Breve : {nombre}.all cortas=true := by decide +kernel')
    texto.append('theorem todasCortas : casos.all cortas=true := by')
    texto.append('  simp only [casos,List.all_append,Bool.and_true,' +
                 ','.join(f'{l}Breve' for l in lotes)+']')
    texto.append('''theorem tercera {b k t s q : Nat} (f : (b,k) ∈ casos)
    (d : 2^(1+s)∣iterar 20 (b+9*2^20*t)+1)
    (x : iterar (21+s) (b+9*2^20*t)=4*q+2) :
    let n := b+9*2^20*t
    ¬Directa n (23+s) ∧ (Directa n (24+s) ↔ s=0 ∧ iterar (23+s) n%2=0) := by
  have a := List.all_eq_true.mp sinSegundo _ f
  exact ⟨plazoPI a d x,reglaPI a (List.all_eq_true.mp todasCortas _ f) d x⟩

#print axioms todasCortas
#print axioms tercera
end RamaImpar.PIP''')
    destino.write_text('\n'.join(texto)+'\n')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--destino', type=Path, required=True)
    generar(parser.parse_args().destino)
