"""Genera los dos árboles de cambios a partir de sus certificados anteriores."""
from argparse import ArgumentParser
from pathlib import Path

from caminos_una_clase import arbol, seguir


BASE = Path(__file__).resolve().parent


def generar(destino):
    codigo = ['import HijasCola', 'namespace HijasCola',
              'set_option maxHeartbeats 8000000', 'set_option maxRecDepth 10000']
    tablas = ((0, 12, 'banda_once_20261215.txt'), (1, 36, 'dos_hijas_20261215.txt'))
    for d, m, nombre in tablas:
        hojas = {}
        codigo.append(f'namespace Hija{d}')
        filas = (BASE/nombre).read_text().splitlines()
        for fila in filas:
            x, y, ruta = fila.split()
            a, b = int(x), int(y)
            puntos = [(a, b)]
            for i in ruta:
                q = seguir(12, 11, puntos[-1], int(i))
                if q is None:
                    raise ValueError(f'Paso inválido en {fila}')
                puntos.append(q)
            if puntos[-1] != (2*a, 2*b-d) or (a, b) in hojas:
                raise ValueError(f'Hoja repetida o destino incorrecto en {fila}')
            hojas[a, b] = ruta
            codigo.extend([f'theorem via_{a}_{b} : Hoja {d} {a} {b} :=',
                           f'  cert (by decide) {puntos[1:-1]} (by decide +kernel) (by decide +kernel)'])
        codigo.extend([f'theorem completa : Tabla {d} {m} := by', '  intro b hb hu'])
        for b in range(1, m+1):
            codigo.extend([f'  by_cases e{b} : b={b}', f'  · rw [e{b}]',
                           '    exact '+arbol(hojas, m, b)])
        codigo.extend(['  omega', '#print axioms completa', f'end Hija{d}'])
    codigo.extend(['''theorem traslado {b x : Nat} (p : 0<b)
    (f : ¬(VecinasLazo.Color x ((b+1)/2) ↔ VecinasLazo.Color x b)) :
    ∃ q, q%24=19 ∧ 3*b≤16*q ∧ q≤7108608*b ∧
      ¬(Copa.Junta x (4*q-2) ↔ Copa.Junta x (4*q-1)) :=
  cambio Hija0.completa Hija1.completa p f

#print axioms traslado
end HijasCola''', ''])
    destino.write_text('\n'.join(codigo), encoding='utf-8')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--destino', type=Path, required=True)
    generar(parser.parse_args().destino)
