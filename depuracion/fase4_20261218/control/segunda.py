"""Tras 3 pasos desde X, k vueltas 110 y 3 pasos finales 100."""
from argparse import ArgumentParser


def avance(x, pasos):
    for _ in range(pasos):
        x = x//2 if x%2 == 0 else (3*x+1)//2
    return x


def clase(k):
    modulo = 8**(k+2)
    # En x=(9X+10)/8 se pide x+5=8^k*(8b+2).
    t = ((2*8**(k+1)-50-9*574085)*pow(9*1594323, -1, modulo))%modulo
    return t, modulo


def posiciones(k, t):
    n = 212383+589824*t
    x = avance(n, 19)
    assert avance(n-1, 19) == 3*x+5
    a = (9**k*((x+5)//8**k)-10)//8
    assert x+5 == ((8*a+10)//9**k)*8**k
    j = 22+3*k
    assert avance(n, j-3) == 8*a+5 and avance(n-1, j-3) == 24*a+20
    assert avance(n, j) == 3*a+2 and avance(n-1, j) == 9*a+8
    return n, a


def buscar(a, paso, n, incremento, limite):
    # Inversión afín en toda la progresión, sin más cifras ternarias.
    cola = [(a, paso, "")]
    total = 0
    while cola:
        m, delta, palabra = cola.pop()
        total += 1
        if total > limite:
            return "interrumpido", total
        if 0 < m < n and delta <= incremento:
            assert avance(m, len(palabra)) == a
            assert avance(m+delta, len(palabra)) == a+paso
            return palabra or "directa", total
        tres = delta
        while tres%3 == 0:
            tres //= 3
        # Un impar consume un factor 3 y cuesta un factor 2.
        if tres*2**(exponente(delta//tres)) > incremento:
            continue
        cola.append((2*m, 2*delta, "0"+palabra))
        if m%3 == 2 and delta%3 == 0:
            cola.append(((2*m-1)//3, 2*delta//3, "1"+palabra))
    return "ninguna", total


def exponente(potencia):
    e = 0
    while potencia > 1:
        potencia //= 3
        e += 1
    return e


def ensayo(tope, limite):
    for k in range(tope+1):
        t, modulo = clase(k)
        n, a = posiciones(k, t)
        n1, a1 = posiciones(k, t+modulo)
        assert n1-n == 9*2**(22+3*k) and a1-a == 3**(15+2*k)
        resultado, coste = buscar(a, a1-a, n, n1-n, limite)
        print(k, "t", t, "razón de pendientes por mil", 1000*(a1-a)//(n1-n),
              "izquierda", resultado, "estados", coste)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tope", type=int, required=True)
    p.add_argument("--limite", type=int, required=True)
    op = p.parse_args()
    if op.tope < 0 or op.limite < 1:
        p.error("Revisar límites")
    ensayo(op.tope, op.limite)
