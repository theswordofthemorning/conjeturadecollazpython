"""Certificado del cociente entre la capacidad de los extremos y la suma de las centrales."""

import argparse
from collections import defaultdict
from fractions import Fraction

from certificar_brecha import certificado, extremos
from cotejar_brecha import hijo_fisico, techo_raiz


def comprobar(a, b, completo):
    unidad = 2**21 if completo else 2**9
    radio = 16000 if completo else 12
    repartos = 10000000 if completo else 5000
    nivel = 8 if completo else 4
    escala = b*unidad
    iniciales = {(0, 2): escala, (1, 1): -4*a*unidad}
    ocupacion, masa, premio, usados = certificado(
        escala, nivel, radio, repartos, iniciales=iniciales)
    constante = -4*a*unidad
    intervalos = extremos(masa, premio+constante, escala, 3)

    residuo = defaultdict(int, iniciales)
    otro_premio = 0
    for estado, peso in ocupacion.items():
        residuo[estado] -= 2*peso
        for paridad in (0,1):
            hijo = hijo_fisico(*estado, paridad)
            residuo[hijo] += peso
            if estado[0] == 0 and hijo[0] == 1:
                otro_premio += peso
    assert sum(residuo.values()) == sum(iniciales.values())
    assert sum(s*v for (s,_),v in residuo.items()) == constante+otro_premio
    residuo.pop((0,0), None)
    assert {e:v for e,v in residuo.items() if v} == {e:v for e,v in masa.items() if v}
    assert premio == otro_premio
    bajo = alto = 64*(otro_premio+constante)
    for (s,d),v in residuo.items():
        superior = 28*64 + min(17*s,167) + techo_raiz(s,d)
        bajo += min(3*64*v,superior*v)
        alto += max(3*64*v,superior*v)
    assert intervalos == (Fraction(bajo,64*escala), Fraction(alto,64*escala))
    if completo:
        assert (intervalos[0] > 0 if (a,b) == (19,50) else intervalos[1] < 0)
    print("cociente probado frente a", Fraction(a,b), "repartos", usados,
          "intervalo de la diferencia", *intervalos)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("perfil", choices=("miniatura","completo"))
    args = p.parse_args()
    for a,b in ((19,50),(2,5)):
        comprobar(a,b,args.perfil == "completo")
