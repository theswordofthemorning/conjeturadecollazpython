"""Verificar los dos certificados de la continuación real sólo con enteros."""
from argparse import ArgumentParser
from array import array
from hashlib import sha256
from pathlib import Path


def leer(ruta, cantidad):
    datos = ruta.read_bytes()
    valores = array('q')
    valores.frombytes(datos)
    assert valores.itemsize == 8 and len(valores) == cantidad
    print(ruta.name, len(valores), min(valores), max(valores), sha256(datos).hexdigest())
    return valores


def binaria(u):
    unidad = 10**8
    modulo, periodo = 2**11, 2**9
    assert pow(3, periodo, modulo) == 1
    assert all(u[a] == (0 if a % 2 else 14*unidad) for a in range(modulo))

    def mayor(i, a):
        # Ambas elevaciones del numerador par antes de dividir por dos.
        b = (i % periodo)*modulo
        return max(u[b+a % modulo], u[b+(a+modulo//2) % modulo])

    impares = []
    error = 0
    for i in range(1, periodo+1):
        tres = 3**i
        cargos = []
        for a in range(modulo):
            actual = u[(i % periodo)*modulo+a]
            if a % 2:
                sube = mayor(i+1, (3*a+1)//2)
                baja = mayor(i-1, (a-tres//3)//2)
                cargos.append(3*unidad+2*sube+baja-3*actual)
            elif i != periodo:
                par = mayor(i, a//2)
                impar = mayor(i, (3*a+1-tres)//2)
                error = max(error, 3*unidad+2*par+impar-3*actual)
        impares.append(max(cargos))
    # Las unidades de ambos lados son 3*unidad. Cada múltiplo de 512
    # aporta en promedio a lo sumo una unidad extra por periodo.
    print('Error máximo, carga mínima, máxima y suma en escala', 3*unidad,
          error, min(impares), max(impares), sum(impares))
    assert 10000*error <= 3*unidad
    assert 100*(sum(impares)+3*unidad) <= 213*periodo*3*unidad


def ternaria(v):
    modulo = 3**12
    minimo = min(v[a] for a in range(modulo) if a % 3)
    assert minimo > 0 and all(v[a] == 0 for a in range(0, modulo, 3))
    margen = None
    # Probar cada destino módulo 3^13. Así no se minimiza ni maximiza
    # una fila en el verificador y se incluye el caso 3 | (2y-1)/3.
    for y in range(1, 3*modulo):
        if not y % 3:
            continue
        padre = 71*v[(2*y) % modulo]
        if (2*y-1) % 3 == 0:
            padre += 87*v[((2*y-1)//3) % modulo]
        diferencia = 401*v[y % modulo]-4*padre
        assert diferencia >= 0, (y, diferencia)
        margen = diferencia if margen is None else min(margen, diferencia)
    print('Destinos, mínimo positivo y margen mínimo', 2*modulo, minimo, margen)


def constantes():
    assert 3*213*1563*10000 < 9999*100*10000
    assert 401**2000 * 200**1332 * 100**668 < 2**21 * 400**2000 * 213**1332 * 87**668
    assert 5**156 * 3**94 > 2**11 * 4**250
    assert 3**10000 > 2**15849
    assert 6000*(15849-10000)+1999*10000 > 6000*9180
    print('Márgenes de tiempo, cambio de pesos, cola y recuento verificados.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Ejecutar con comprobaciones activas')
    p = ArgumentParser()
    p.add_argument('--binaria', type=Path, required=True)
    p.add_argument('--ternaria', type=Path, required=True)
    args = p.parse_args()
    binaria(leer(args.binaria, 2**20))
    ternaria(leer(args.ternaria, 3**12))
    constantes()
