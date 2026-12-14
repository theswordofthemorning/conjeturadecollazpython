"""Comparar el número de caminos y el peso por inversa de la raíz de la pendiente."""
from argparse import ArgumentParser
from pathlib import Path

from control_umbral import PAR, comun

ESCALA = 10**9
PESOS = (1414213563, 816496581)


def filas():
    _, _, grafo = comun()
    estados = [e for e in grafo if e[2] == 2]
    assert len(estados) == 20 and estados[0] == PAR
    return [[(estados.index(w), bit) for w, bit in grafo[e] if w in estados]
            for e in estados]


def aplicar(aristas, vector, pesos):
    return [sum(vector[j]*pesos[b] for j, b in fila) for fila in aristas]


def aproximar(aristas, pesos):
    vector = [1]*len(aristas)
    for _ in range(200):
        vector = aplicar(aristas, vector, pesos)
    return [10**14*x//min(vector) for x in vector]


def certificar():
    g = filas()
    for j in range(len(g)):
        v = [int(i == j) for i in range(len(g))]
        for _ in range(30):
            v = aplicar(g, v, [1, 1])
        assert min(v) > 0
    assert PESOS[0]**2 > 2*ESCALA**2 and 3*PESOS[1]**2 > 2*ESCALA**2
    u = aproximar(g, (1, 1))
    v = aproximar(g, PESOS)
    assert max(u) < 7*min(u) and max(v) < 21*min(v)
    for x, y in zip(u, aplicar(g, u, (1, 1))):
        assert 1303321876*x <= ESCALA*y <= 1303321877*x
    for x, y in zip(v, aplicar(g, v, PESOS)):
        assert y <= 1302067000*x
    assert 1302067**21 < 256*10**126
    assert 1302067**2*1001 < 1303321**2*1000
    print('M^30 positiva. Valores por un millón entre 1303321,876 y 1303321,877.')
    print('Mayorante ponderado 1302067 por millón. Su potencia 21 es inferior a 256.')
    for i, (fila, x, y) in enumerate(zip(g, u, v)):
        print(i, fila, x, y)
    return g, u, v


def generar(g, u, v):
    def funcion(nombre, valores):
        return ('def '+nombre+' : Fin 20 → Nat\n'+
                ''.join(f'  | {i} => {x}\n' for i, x in enumerate(valores))+'\n')
    ramas = ['  | '+str(i)+' => '+ ' + '.join(
        f'{"uno" if bit else "cero"} * x {j}' for j, bit in fila) for i, fila in enumerate(g)]
    cabecera = '''/- Generado por control_tasa_siete.py a partir de los 20 estados de SIETE.md. -/
namespace TasaSiete

def operador (cero uno : Nat) (x : Fin 20 → Nat) : Fin 20 → Nat
'''+ '\n'.join(ramas)+'\n\n'
    datos = cabecera+funcion('u', u)+funcion('v', v)
    return datos.replace('| 19 =>', '| _ =>')+'''theorem filas :
    ∀ i : Fin 20, (1303321876 * u i ≤ 1000000000 * operador 1 1 u i ∧
      1000000000 * operador 1 1 u i ≤ 1303321877 * u i) ∧
      operador 1414213563 816496581 v i ≤ 1302067000 * v i ∧
      10^14 ≤ u i ∧ u i < 7 * 10^14 ∧ 10^14 ≤ v i ∧ v i < 21 * 10^14 := by
  decide +kernel

theorem factores :
    2 * (10^9)^2 < 1414213563^2 ∧ 2 * (10^9)^2 < 3 * 816496581^2 ∧
    1302067^21 < 256 * 10^126 ∧ 1302067^2 * 1001 < 1303321^2 * 1000 := by
  decide +kernel

#print axioms filas
#print axioms factores
end TasaSiete
'''


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    args.salida.write_text(generar(*certificar()), encoding='utf-8')
