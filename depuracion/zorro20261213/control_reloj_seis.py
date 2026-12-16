"""Comprobación de las dos transiciones desde cada representante y tabla para Lean."""
from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction


def empaquetar(valores):
    assert all(0 <= v < 2**17 for v in valores)
    return sum(z << (17*j) for j, z in enumerate(valores))


def comprobar(ruta, destino):
    filas = [list(map(int, linea.split())) for linea in ruta.read_text().splitlines()]
    assert len(filas) == 32 and all(len(fila) == 65 for fila in filas)
    precios = [fila[0] for fila in filas]
    unidades = 4096
    assert min(precios) > 0

    def w(i, a):
        return filas[i % 32][1+a % 64]

    casos = [0, 0, 0]
    for i in range(1, 33):
        for a in range(-64, 64):
            if a % 2:
                casos[0] += 1
                x, y = (3*a+1)//2, (a-3**(i-1))//2
                esperado = Fraction(3*w(i+1, x)+w(i-1, y), 4)
                assert esperado+unidades <= w(i, a)+precios[i % 32]
            elif i == 32 and a % 64 == 0:
                casos[1] += 1
                assert all(w(i, a) >= w(i, z)+8*unidades for z in range(1, 64, 2))
            else:
                casos[2] += 1
                x, y = a//2, (3*a+1-3**i)//2
                assert 2*unidades+w(i, x)+w(i, y) <= 2*w(i, a)
    print('Discordancias, excepciones y pasos comunes', *casos)
    print('Suma de tarifas, media corregida', sum(precios), Fraction(sum(precios)+unidades, 32*unidades))
    print('Rango de W', min(min(r[1:]) for r in filas), max(max(r[1:]) for r in filas))
    codigo = ['import RelojSeis', 'namespace RelojSeis', 'set_option maxHeartbeats 6000000',
              'set_option maxRecDepth 16000', 'def importes : Nat := '+str(empaquetar(precios)),
              'def matriz : Nat → Nat']
    for i, t in enumerate(filas):
        codigo.append(f'  | {i} => {empaquetar(t[1:])}')
    codigo += ['  | _ => 0', '']
    for i in range(32):
        codigo.append(f'theorem fila{i} : Fila importes matriz {i} := by decide +kernel')
    codigo += ['theorem completas : Todas importes matriz := by','  intro i hi']
    for i in range(32):
        codigo += [f'  by_cases e{i} : i={i}', f'  · rw [e{i}]; exact fila{i}']
    codigo += ['  omega','theorem media : total importes 32=313393 := by decide +kernel',
               '#print axioms completas','#print axioms media','end RelojSeis', '']
    destino.write_text('\n'.join(codigo))


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--ruta', type=Path, required=True)
    p.add_argument('--destino', type=Path, required=True)
    comprobar(**vars(p.parse_args()))
