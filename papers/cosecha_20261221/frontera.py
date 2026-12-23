"""Dos ensayos exactos para la fecha universal con 18 impares.

Python 3, sin dependencias. Ejecutar con python3 -B frontera.py.
Sólo se prueban dos residuos y dos destinos, uno por residuo.
"""

PREFIJO = 16
MODULO = 2**PREFIJO * 9
FECHA = 238_977
CASOS = ((65_535, 2_869_815_595), (524_287, 3_257_236_084))


def exigir(condicion, mensaje):
    if not condicion:
        raise ArithmeticError(mensaje)


def avanzar(x, pasos):
    peso = 0
    for _ in range(pasos):
        if x % 2:
            peso += 1
            x = 3 * x + 1
        x //= 2
    return x, peso


def buscar(pasos, base, destino):
    """Busca 3·2^i + 2^j = 2^pasos·destino − 9·base (mod 3^20)."""
    modulo = 3**20
    objetivo = (pow(2, pasos, modulo) * destino - 9 * base) % modulo
    # Si una potencia se repite basta guardar su último índice j.
    # Para cada i existe un j válido si y sólo si ese último j supera i.
    ultimo = {}
    potencia = 1
    for j in range(pasos):
        ultimo[potencia] = j
        potencia = 2 * potencia % modulo
    potencia = 1
    for i in range(pasos - 1):
        j = ultimo.get((objetivo - 3 * potencia) % modulo, -1)
        if i < j:
            return i, j
        potencia = 2 * potencia % modulo
    return None


def verificar(resto, destino):
    base, peso = avanzar(resto, PREFIJO)
    exigir(peso == PREFIJO and destino % 3, "Prefijo o destino incorrecto")
    # Tras el prefijo, todo origen de esta clase vale base + 3^18·t.
    pasos = FECHA - PREFIJO
    exigir(buscar(pasos - 1, base, destino) is None, "Hay un par antes del plazo")
    par = buscar(pasos, base, destino)
    exigir(par is not None, "Falta un par en el plazo")
    i, j = par
    numerador = (destino << pasos) - 3 * (1 << i) - (1 << j) - 9 * base
    t, residuo = divmod(numerador, 3**20)
    exigir(residuo == 0 and t >= 0, "No se recuperó un índice válido")
    origen = resto + MODULO * t
    z, peso = avanzar(origen, PREFIJO)
    exigir(peso == PREFIJO and z == base + 3**18 * t, "Falló el prefijo")
    # Recorrer los tramos pares en una sola división exacta cada uno.
    anterior = -1
    for posicion in (i, j):
        z, residuo = divmod(z, 1 << (posicion - anterior - 1))
        exigir(residuo == 0 and z % 2 == 1, "Paridades incorrectas")
        z = (3 * z + 1) // 2
        peso += 1
        anterior = posicion
    exigir(z == destino << (pasos - j - 1) and peso == 18, "Llegada incorrecta")
    print(f"r={resto} y={destino} d={FECHA - 1} sin par, "
          f"d={FECHA} verificado con i={i} j={j}")


if __name__ == "__main__":
    for caso in CASOS:
        verificar(*caso)
