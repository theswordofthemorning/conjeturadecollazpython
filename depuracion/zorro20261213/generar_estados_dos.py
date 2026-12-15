"""Regiones finitas del retroceso cuando se dejan dos impares entre pares."""
from argparse import ArgumentParser
from collections import Counter, deque
from pathlib import Path


def regiones():
    # El tercer índice indica si se puede retirar un impar seguido de par.
    frontera = set()
    for k in range(1, 9):
        for delta in [1, 2]:
            D, resto = divmod(9*2**k+2**(k-1)*delta-1, 3)
            if not resto:
                frontera.add((k, D, 1))
    # Sólo se accede desde fuera quitando un par sin gastar pares de visita.
    R = 2**9
    for D in range(R+1, (10*R-1)//3+1):
        frontera.add((9, D, 1))
    cola = deque(frontera)
    while cola:
        k, D, r = cola.popleft()
        for t in range(1+r):
            for b in range(9-k+t):
                i = k+b-t
                F, resto = divmod(2**b*(2*D+1)+(3-7*t)*2**i-1, 3)
                if resto:
                    continue
                assert 1 <= i < 9 and F >= 1 and 4*F < 13*2**i
                assert t or F > 2**i
                hijo = (i, F, 1-t)
                if hijo not in frontera:
                    frontera.add(hijo)
                    cola.append(hijo)
    return {(k, D, r) for k, D, r in frontera if k < 9}


def guardar(salida):
    datos = regiones()
    lineas = [
        '/- Generada por generar_estados_dos.py. Se comprueban las transiciones',
        '   y las anclas en el núcleo de Lean sin confiar en el generador. -/',
        'namespace RamaImpar',
        'def mascaraDos : Nat → Nat → Nat',
    ]
    print('k, sin permiso de par, con permiso de par')
    for k in range(1, 9):
        cuenta = Counter(r for i, D, r in datos if i == k)
        print(k, cuenta[0], cuenta[1])
        for a in range(2):
            m = sum(1 << D for i, D, r in datos if (i, r) == (k, a))
            linea = '0' if a == 0 else '_'
            lineas.append(f'  | {k}, {linea} => {m}')
    lineas.extend(['  | _, _ => 0', 'end RamaImpar'])
    (salida/'MascarasDos.lean').write_text('\n'.join(lineas)+'\n')
    terminales = {(k, D) for k, D, r in datos if k <= 6 and 4*D < 13*2**k}
    print('Estados, pares de valores terminales', len(datos), len(terminales))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida', type=Path, required=True)
    guardar(parser.parse_args().salida)
