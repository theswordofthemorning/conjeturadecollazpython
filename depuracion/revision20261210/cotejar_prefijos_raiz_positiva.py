"""Certifica las comparaciones de sufijos de siete prefijos previos al descenso."""
from functools import lru_cache
from fractions import Fraction
from itertools import product


def afin(palabra):
    impares = aditivo = 0
    for indice, paso in enumerate(palabra):
        if paso == "O":
            impares += 1
            aditivo = 3 * aditivo + 2**indice
    return impares, aditivo


def cotejar(palabra):
    for j in range(1, len(palabra)):
        prefijo = palabra[:j]
        k, c = afin(prefijo)
        assert 3**k >= 2**j
        for h in range(1, j + 1):
            for sufijo in product("EO", repeat=h):
                if sufijo[-1] == prefijo[-1]:
                    continue
                b, d = afin(sufijo)
                diferencia = 2**h*c - 2**j*d
                if diferencia % 3**b:
                    continue
                if h < j:
                    assert 2**h * 3**k > 2**j * 3**b
                else:
                    assert 0 < c - d < 3**k
    k, _ = afin(palabra)
    assert 3**k < 2**len(palabra)


if __name__ == "__main__":
    prefijos = ("OOEE", "OOEOE", "OOOEE", "OOOEOEE", "OOOOEOEE",
                "OOOOOOEOEEEE", "OOOOOOOEOEEEE")
    for palabra in prefijos:
        cotejar(palabra)
        assert not any(palabra.startswith(otra) for otra in prefijos if otra != palabra)
    print(sum(Fraction(1, 2**(len(palabra)-2)) for palabra in prefijos))

@lru_cache(None)
def sufijos(longitud):
    return [(afin(palabra), palabra[-1])
            for palabra in product("EO", repeat=longitud)]


def sitio_ampliado(palabra):
    j = len(palabra)
    k, c = afin(palabra)
    for h in range(1, j + 1):
        for (b, d), ultimo in sufijos(h):
            if ultimo == palabra[-1] or (2**h*c - 2**j*d) % 3**b:
                continue
            if h < j:
                if 2**h * 3**k < 2**j * 3**b:
                    return False
            elif not (0 < c-d < 3**k or
                      (k > b and 2*3**b < c-d < 3*3**k)):
                return False
    return True


def descensos_certificados(palabra, plazo):
    k, _ = afin(palabra)
    if 3**k < 2**len(palabra):
        yield palabra
    elif len(palabra) < plazo and sitio_ampliado(palabra):
        for paso in "OE":
            yield from descensos_certificados(palabra + paso, plazo)


if __name__ == "__main__":
    assert sitio_ampliado("O")
    hojas = list(descensos_certificados("OO", 13))
    masa = sum(Fraction(1, 2**(len(hoja)-2)) for hoja in hojas)
    assert len(hojas) == 61 and masa == Fraction(1406, 2048)
    print(len(hojas), masa)


def desenlace_a_trece(residuo):
    modulo = 2**13
    factor = 3**13
    origen = factor * ((residuo * pow(factor, -1, modulo)) % modulo)
    incremento = factor * modulo
    sitio, pendiente = origen, incremento
    for j in range(14):
        if (pendiente, sitio) < (incremento, origen):
            return "descenso"
        capa = {(sitio, pendiente)}
        for _ in range(13):
            pares = {(2*x, 2*a) for x, a in capa}
            impares = {((2*x-1)//3, 2*a//3) for x, a in capa if x % 3 == 2}
            capa = pares | impares
            if any((a, x) < (incremento, origen) for x, a in capa):
                return "visita"
        if j < 13:
            if sitio % 2:
                sitio = (3*sitio+1)//2
                pendiente *= 3
            else:
                sitio //= 2
            pendiente //= 2
    return "pendiente"


if __name__ == "__main__":
    from collections import Counter

    reparto = Counter(desenlace_a_trece(r) for r in range(3, 8192, 4))
    assert reparto == {"descenso": 1406, "visita": 400, "pendiente": 242}
    print(reparto)


def clasificar_sitio(j, k, aditivo, ultimo_impar):
    # Referencia racional aditivo/2^j; al retroceder se pierde un bit.
    capa = [(aditivo, 0)]
    seguro = True
    for h in range(1, j + 1):
        denominador = 2**(j-h)
        nueva = []
        for numerador, b in capa:
            if h > 1 or ultimo_impar:
                nueva.append((numerador, b))
            diferencia = numerador - denominador
            if (h > 1 or not ultimo_impar) and diferencia % 3 == 0:
                nueva.append((diferencia // 3, b+1))
        capa = nueva
        for numerador, b in capa:
            izq = 3**k
            der = denominador * 3**b
            if izq < der or (izq == der and numerador < 0):
                return "visita"
            if h == j:
                if numerador == -1:
                    return "visita"  # El inverso impar fija −1 y reduce la pendiente.
                raiz_pequena = 0 < numerador * 3**b < izq
                solo_ciclo = numerador > 2 and izq > 3**b and numerador * 3**b < 3*izq
                if not (numerador == 0 or raiz_pequena or solo_ciclo):
                    seguro = False
    return "seguro" if seguro else "abierto"


def reparto_racional(plazo):
    from collections import Counter
    reparto = Counter()

    def recorrer(j, k, aditivo, ultimo_impar, seguro):
        peso = 2**(plazo-j)
        if 3**k < 2**j:
            reparto["descenso" if seguro else "descenso abierto"] += peso
            return
        resultado = clasificar_sitio(j, k, aditivo, ultimo_impar)
        if resultado == "visita":
            reparto["visita"] += peso
        elif j == plazo:
            reparto["continúa"] += peso
        else:
            seguro = seguro and resultado == "seguro"
            recorrer(j+1, k+1, 3*aditivo + 2**j, True, seguro)
            recorrer(j+1, k, aditivo, False, seguro)

    recorrer(2, 2, 5, True, True)
    return reparto


if __name__ == "__main__":
    assert reparto_racional(13) == {"descenso": 1406, "visita": 400, "continúa": 242}
    print(reparto_racional(18))
