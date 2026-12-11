"""Cotejo vectorizado desde las dos órbitas físicas; requiere NumPy."""

from argparse import ArgumentParser
from math import isqrt

import numpy as np


UNIDAD = 2**20


def paso(valores):
    return np.where(valores % 2, (3*valores+1)//2, valores//2)


def raices(numerador, denominador):
    # La aproximación sólo propone el candidato; las desigualdades enteras lo certifican.
    k = np.sqrt(numerador/denominador).astype(np.int64)
    assert np.all(k*k*denominador <= numerador)
    assert np.all(numerador < (k+1)*(k+1)*denominador)
    return k, k + (k*k*denominador != numerador)


def bordes(nivel, d, potencia):
    vivo = (nivel != 0) | (d != 0)
    inferior = 3*UNIDAD + (nivel == 0)*(4*UNIDAD//3)
    inferior += ((nivel == 1) & (d % 2 != 0) & (d != 1))*(2*UNIDAD//3)
    _, arriba = raices((4*potencia+abs(d))*256**2, potencia)
    superior = 28*UNIDAD + np.minimum(17*nivel, 167)*(UNIDAD//64) + arriba*(UNIDAD//(64*256))
    return (inferior*vivo).astype(np.uint32), (superior*vivo).astype(np.uint32)


def calcular(completo):
    niveles, radio, pasos, compacta = (11, 131072, 512, 54000) if completo else (4, 128, 12, 64)
    ancho = 2*radio+1
    d = np.tile(np.arange(-radio, radio+1, dtype=np.int64), niveles+1)
    s = np.repeat(np.arange(niveles+1, dtype=np.int64), ancho)
    potencia = 3**s
    inferior, superior = bordes(s, d, potencia)
    parada_inferior = inferior.copy()
    parada_superior = superior.copy()
    premio = ((s == 0) & (d % 2 != 0)).astype(np.uint32)*UNIDAD
    fuera_inferior = np.zeros_like(premio)
    fuera_superior = np.zeros_like(premio)
    indices = []
    # Ambas ramas se obtienen con el paso abreviado y los contadores de
    # impares de la pareja (x, 3**s*x+d). El bit de x elige la rama.
    for x in (0, 1):
        y = potencia*x + d
        saldo = s + (y % 2) - x
        nuevo_nivel = np.abs(saldo)
        factor = 3**nuevo_nivel
        tx, ty = paso(x), paso(y)
        nuevo_d = np.where(saldo >= 0, ty-factor*tx, tx-factor*ty)
        fuera = (nuevo_nivel > niveles) | (abs(nuevo_d) > radio)
        inf, sup = bordes(nuevo_nivel[fuera], nuevo_d[fuera], factor[fuera])
        fuera_inferior[fuera] += inf
        fuera_superior[fuera] += sup
        # Las aristas exteriores se dirigen al cero absorbente, que vale cero.
        indices.append(np.where(fuera, radio, nuevo_nivel*ancho+nuevo_d+radio).astype(np.int32))
    izquierdo, derecho = indices
    for _ in range(pasos):
        forzado_i = premio + (inferior[izquierdo]+inferior[derecho]+fuera_inferior)//2
        forzado_s = premio + (superior[izquierdo]+superior[derecho]+fuera_superior+1)//2
        inferior = np.maximum(parada_inferior, forzado_i)
        superior = np.minimum(parada_superior, forzado_s)
    indices_centrales = np.arange(radio-compacta+1, radio+compacta, 2)
    restos = d[indices_centrales]
    admisible = 28*UNIDAD + (UNIDAD//(64*256))*np.array([
        isqrt(int(4+abs(j))*256**2) for j in restos], dtype=np.int64)
    excesos = forzado_s[indices_centrales].astype(np.int64)-admisible
    peor = np.argmax(excesos)
    referencia = int(forzado_i[ancho+radio+1])
    print('unidad', UNIDAD)
    print('caja', niveles, radio, pasos)
    print('compacta', compacta)
    print('exceso_y_resto', excesos[peor], restos[peor])
    print('minimo_forzado', referencia)
    for nivel, resto in ((0, 1), (1, 1), (2, 1), (2, -1)):
        i = nivel*ancho+resto+radio
        print('salidas', nivel, resto, inferior[i], superior[i])
    if completo:
        assert excesos[peor] <= 0 and referencia >= 3*UNIDAD


if __name__ == '__main__':
    argumentos = ArgumentParser(description=__doc__)
    argumentos.add_argument('perfil', choices=['miniatura', 'completo'])
    calcular(argumentos.parse_args().perfil == 'completo')
