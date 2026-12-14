"""Coteja los casos de la prueba de plantillas mediante máscaras binarias."""
from argparse import ArgumentParser
from collections import Counter


def ejecutar(tope, periodo, pasos):
    k = pasos//2
    if not __debug__ or not 1 <= periodo <= k or not 1 <= tope:
        raise ValueError('Usar comprobaciones activas, tope positivo y 1 <= periodo <= pasos//2')
    cuenta = Counter()
    for x in range(1, tope+1):
        entrada = x
        paridades = 0
        estados = [entrada]
        for i in range(pasos):
            bit = entrada % 2
            paridades |= bit << i
            entrada = (entrada*(1+2*bit)+bit)//2
            estados.append(entrada)
        for h in range(1, periodo+1):
            distancia = ((paridades ^ (paridades >> h)) & (2**k-1)).bit_count()
            repeticiones = (2**(h*((pasos+h-1)//h))-1)//(2**h-1)
            for bloque in range(2**h):
                patron = bloque*repeticiones % (2**pasos)
                diferencia = paridades ^ patron
                errores = diferencia.bit_count()
                assert distancia <= 2*errores
                cuenta['extremos'] += 1
                if estados[k] != estados[k+h]:
                    cuenta['distintas'] += 1
                elif (diferencia >> k) % (2**h) == 0:
                    assert diferencia >> k == 0
                    cuenta['cola'] += 1
                    cuenta['cola_con_errores_previos'] += int(errores > 0)
                else:
                    assert (pasos-k)//h <= errores
                    cuenta['por_vuelta'] += 1
    print('Orígenes 1 a', tope, 'períodos 1 a', periodo, 'pasos', pasos, 'corte', k)
    for clave, valor in sorted(cuenta.items()):
        print(clave, valor)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--tope', required=True, type=int)
    parser.add_argument('--periodo', required=True, type=int)
    parser.add_argument('--pasos', required=True, type=int)
    opciones = parser.parse_args()
    ejecutar(opciones.tope, opciones.periodo, opciones.pasos)
