"""Construye enteros de las ventanas extremas y certifica ejemplos que llegan a uno."""
import argparse

from cotejar_una_progresion_suficiente import paso


def logaritmo_ternario(objetivo, grado):
    exponente = int(objetivo % 3 == 2)
    modulo, orden = 3, 2
    for _ in range(1, grado):
        modulo *= 3
        opciones = [exponente + i*orden for i in range(3)]
        exponente, = [e for e in opciones if pow(2, e, modulo) == objetivo % modulo]
        orden *= 3
    return exponente, orden


def cotejar_arbol(x, reloj):
    destinos = {x}
    y = x
    for _ in range(reloj):
        y = paso(y)
        destinos.add(y)
    arbol, frontera = destinos.copy(), destinos
    for _ in range(reloj):
        nuevos = {2*y for y in frontera} | {(2*y-1)//3 for y in frontera if y % 3 == 2}
        frontera = nuevos - arbol
        arbol.update(frontera)
    assert {a for a in arbol if a <= 2*x} == {x, (4*x-1)//3, (3*x+1)//2, 2*x}
    assert min(a for a in arbol if a % 24 == 3) == 64*x+35
    print(f'Árbol literal de la ventana: {len(arbol)} sitios distintos, cuatro hasta 2x.')


def primera_visita_de_un_menor(x, reloj, plazo):
    def fechas(n):
        ruta = {}
        while n not in ruta:
            if len(ruta) > plazo:
                raise ValueError(f'Falta cerrar el camino que pasa por {n}.')
            ruta[n] = len(ruta)
            n = paso(n)
        assert 1 in ruta
        return ruta

    cotejar_arbol(x, reloj)
    destino = fechas(x)
    primera = None
    for a in range(1, x):
        visitante = fechas(a)
        for y in visitante.keys() & destino.keys():
            encuentro = destino[y], visitante[y], a, y
            if primera is None or encuentro < primera:
                primera = encuentro
    print(f'x={x}, visita primera por reloj del destino (j,h,a,y)={primera}, '
          f'llegada al 1 en {destino[1]}.')


def construir(r, q, reloj, plazo, exponente_hasta, arbol_hasta):
    B = reloj+3
    binario, ternario = 1 << B, 3**(reloj+1)
    k = (r+q)*pow(q*binario, -1, ternario) % ternario
    x = binario*(k+ternario)-1
    assert (q*x-r) % ternario == 0 and (x+1) % binario == 0
    assert q*x >= (r+q)*((1 << reloj)+1)
    y = x
    for t in range(plazo+1):
        if y == 1:
            break
        if t < plazo:
            y = paso(y)
    llegada = str(t) if y == 1 else f'pendiente en {plazo}'
    print(f'L={reloj}, primer representante sobre el período: {x.bit_length()} bits, '
          f'llegada al 1={llegada}.' + (f' x={x}.' if reloj <= 20 else ''))
    if reloj <= arbol_hasta:
        cotejar_arbol(x, reloj)

    # La segunda construcción fuerza una potencia de dos al salir de la rampa.
    if reloj > exponente_hasta:
        return
    modulo = 3**B * ternario
    objetivo = (3**B*(r+q)*pow(q*binario, -1, modulo)-1) % modulo
    exponente, orden = logaritmo_ternario(objetivo, B+reloj+1)
    minimo = 2*B+reloj+(r+q).bit_length()+4
    exponente += max(0, (minimo-exponente+orden-1)//orden)*orden
    resto = (pow(2, exponente, modulo)+1) % modulo
    u, sobrante = divmod(resto, 3**B)
    assert not sobrante and (q*(binario*u-1)-r) % ternario == 0
    assert exponente >= minimo and exponente % 2
    print(f'Familia con T^B(x)=2^k: B={B}, k de {exponente.bit_length()} bits, '
          f'orden módulo 3^(B+L+1) de {orden.bit_length()} bits.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--relojes', type=int, nargs='+', required=True)
    ap.add_argument('--pasos', type=int, required=True)
    ap.add_argument('--exponente-hasta', type=int, required=True,
                    help='Mayor L para el que se construye además el logaritmo discreto.')
    ap.add_argument('--arbol-hasta', type=int, required=True)
    ap.add_argument('--ejemplos', nargs='*', default=[], help='Pares x,L para cotejar todos los menores.')
    args = ap.parse_args()
    if min(args.relojes) < 8 or min(args.pasos, args.exponente_hasta, args.arbol_hasta) < 0:
        ap.error('Se requieren relojes desde ocho y límites no negativos.')
    for reloj in args.relojes:
        construir(737902, 6385, reloj, args.pasos, args.exponente_hasta, args.arbol_hasta)
    for ejemplo in args.ejemplos:
        x, reloj = map(int, ejemplo.split(','))
        if x < 2 or reloj < 0:
            ap.error('Los ejemplos necesitan x≥2 y reloj no negativo.')
        primera_visita_de_un_menor(x, reloj, args.pasos)
