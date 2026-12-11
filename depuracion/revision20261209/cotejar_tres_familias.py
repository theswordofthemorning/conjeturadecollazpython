"""Recuenta tres clases mediante trayectorias e inversas, sin la recurrencia del inventario."""
from censar_encuentros_menores import menor_fisico
from cotejar_brecha import paso
from criba_predecesoras import construir


def pasa(m, desde, hasta):
    y = m
    for j in range(hasta + 1):
        if j >= desde and (y < m or menor_fisico(y, m, 7, 11)):
            return False
        y = paso(y)
    return True


def etiqueta(n, k):
    peso = 0
    for _ in range(k):
        peso += n % 2
        n = paso(n)
    return n, peso


def comprobar_rampas():
    for t in range(3, 16):
        for u in range(1, 64, 2):
            m = 2**t*u - 1
            z = 3**(t-2)*u
            if z % 4 != 3:
                continue
            alumnos = {etiqueta(m-i, t+2) for i in (1, 2, 3)}
            assert alumnos == {((3*z-1)//4, t-1)}
            x, s = etiqueta(m-3, t+3)
            y, q = etiqueta(m, t+3)
            signo = 1 if z % 8 == 3 else -1
            assert y == 9*x+signo and q == s+2
    for h, esperados in [(5, (1, 0)), (8, (19, 9))]:
        cantidades = []
        for signo in (1, -1):
            casos = 0
            for x in range(1, 2**h+1):
                y, s = etiqueta(x, h)
                z, q = etiqueta(9*x+signo, h)
                casos += y == z and s == q+2
            cantidades.append(casos)
        assert tuple(cantidades) == esperados
        print(f"Triángulos a h={h}, clases fundidas de los signos + y −: {cantidades} / {2**h}.")


def main():
    comprobar_rampas()
    modulo, _, eliminados = construir(9)
    L = 2**18
    inverso = pow(L, -1, modulo)
    minimos = {}
    for x in range(L):
        minimos.setdefault(etiqueta(x, 18), x)
    for k in (17, 18):
        for x in (2**(k-1)-1, 2**k-1):
            objetivo = etiqueta(x, k)
            assert all(etiqueta(y, k) != objetivo for y in range(x))
    for r, ejemplo in [(190207, 714495), (236031, 4954623), (183295, 4115455)]:
        assert minimos[etiqueta(r, 18)] == r-3
        assert len({etiqueta(x, 17) for x in range(r-3, r+1)}) == 2
        assert etiqueta(r, 17) != etiqueta(r-1, 17)
        assert ejemplo % L == r and ejemplo % modulo not in eliminados and pasa(ejemplo, 0, 32)
        for n in (ejemplo-1, ejemplo+1):
            if n % 9 == 0:
                assert {etiqueta(n//9, j)[0] for j in range(33)}.isdisjoint(
                    {etiqueta(ejemplo, j)[0] for j in range(33)})
        # La comparación por pendientes queda estabilizada; el certificado de bordes
        # de Vicuñas permite transferir estas clases a todos los representantes m>=2.
        prefijos = 0
        for c in range(modulo):
            if c not in eliminados:
                m = r + L * (((c-r)*inverso) % modulo + modulo*10**12)
                prefijos += pasa(m, 0, 18)
        # Tras doce impares el residuo ternario del sitio es independiente de c.
        sufijos = sum(pasa(r + L*b + 2**32 * 10**12, 19, 32) for b in range(2**14))
        caminos = []
        for x in range(ejemplo-3, ejemplo+1):
            s = 0
            for _ in range(18):
                s += x%2
                x = paso(x)
            caminos.append((x, s))
        assert len(set(caminos)) == 1 and caminos[0][1] == 12
        assert prefijos * sufijos == 14038076
        print(f"r={r}: {prefijos} restos ternarios × {sufijos} extensiones binarias; "
              f"m={ejemplo}, alumnos m−3..m, destino y peso {caminos[0]}.")


if __name__ == "__main__":
    main()
