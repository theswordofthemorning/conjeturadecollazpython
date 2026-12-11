"""Suma la frontera de impares de la última altura anterior al descenso."""
from array import array
from fractions import Fraction
from functools import lru_cache

from cotejar_prefijos_del_maximo import reconocedor
from cotejar_rampas_cuarto_absoluto import tiene_aditivo


def magnitud(z):
    return (3*z-1)//2 if z%2 else z//2


def clasificador(limite, t):
    ciclos = ((1,), (5,7,10), (17,25,37,55,82,41,61,91,136,68,34))
    entradas = [(ciclo, i) for ciclo in ciclos for i in range(len(ciclo))]
    indice = array('B', [0])*(limite+1)
    distancias = array('H', [0])*(limite+1)
    pesos = array('H', [0])*(limite+1)
    for clave, (ciclo, i) in enumerate(entradas, 1):
        assert magnitud(ciclo[i]) == ciclo[(i+1)%len(ciclo)]
        if ciclo[i] <= limite:
            indice[ciclo[i]] = clave

    def clasificar(z):
        camino = []
        while z > limite or not indice[z]:
            camino.append(z)
            if len(camino) >= t:
                raise ValueError('Se necesita ampliar el cotejo de órbitas negativas.')
            z = magnitud(z)
        clave, distancia, peso = indice[z], distancias[z], pesos[z]
        for z in reversed(camino):
            distancia += 1
            peso += z%2
            if z <= limite:
                indice[z], distancias[z], pesos[z] = clave, distancia, peso
        return clave, distancia, peso

    return entradas, clasificar


def mantener_altura(z, k):
    potencia = 1
    for h in range(1,k+1):
        if z%2:
            z = (3*z+1)//2
            potencia *= 3
        else:
            z //= 2
        if potencia < 1<<h:
            return False
    return True


def comprobar_primer_cruce(t, potencias, j):
    """Descarte independiente por el primer prefijo que rebasa la pendiente."""
    s = t+1
    q = potencias[-1]
    raiz = -pow(2,t-j,q)%q
    filtro = [mantener_altura(z,12) for z in range(4096)]
    examinados = aceptados = 0
    for r, p in enumerate(potencias[1:], 1):
        h = ((p<<j)//q).bit_length()-1
        if h < r or (p<<(j+1)) > 3*(q<<h):
            continue
        b0 = ((raiz%p)<<h)%p
        k = min(80,h)
        unidad = 1<<k
        n0 = -b0*pow(p,-1,unidad)%unidad
        # Cada prefijo directo de un primer cruce tiene ganancia ≥1.
        # En particular 2^posición_i ≤ 3^i y el aditivo es a lo sumo r*p/3.
        for i in range((r*p//3-b0)//p+1):
            z = (n0-i)%unidad
            if h >= 12 and not filtro[z%4096]:
                continue
            if not mantener_altura(z,k):
                continue
            b = b0+i*p
            examinados += 1
            if tiene_aditivo(b,r,h,potencias):
                assert (r,h,b) == (s,j,q-(1<<t))
                aceptados += 1
    assert aceptados == 1
    print(f't={t}, descarte independiente del primer cruce: {examinados} aditivos, un empate.')


def cotejar(t, banda):
    s = t+1
    potencias = [3**r for r in range(s+1)]
    q = potencias[-1]
    j = q.bit_length()-1
    a = j-t
    comprobar_primer_cruce(t,potencias,j)
    u = pow(2, -t, 3)  # m múltiplo de tres
    assert (1<<(t+10)) < q
    ancho = Fraction(s, 3)+Fraction(1, 1024)
    limite = int(ancho*(1<<(banda-1)))
    entradas, clasificar = clasificador(limite, t)
    reconocer = reconocedor(potencias)

    @lru_cache(maxsize=None)
    def remate(clave, distancia, peso, l):
        ciclo, inicio = entradas[clave-1]
        vueltas, n = divmod(t+l-distancia, len(ciclo))
        assert vueltas >= 0
        r = s-peso-vueltas*sum(z%2 for z in ciclo)
        r -= sum(ciclo[(inicio+i)%len(ciclo)]%2 for i in range(n))
        z = ciclo[(inicio+n)%len(ciclo)]
        return 0 <= r <= a and tiene_aditivo(potencias[r]*z-1, r, a, potencias)

    frontera = Fraction(0)
    cuentas = []
    for l in range(banda):
        cuenta = [0,0,0]
        for v in range(1, int(ancho*(1<<l))+1, 2):
            legal = remate(*clasificar(v), l)
            if l < 3 or legal:
                assert legal == reconocer(q*v-(1<<(t+l)), s, j+l)
            if legal:
                resto = ((u<<((t+l)%2))-v)%3
                cuenta[resto] += 1
        if l == 0:
            assert cuenta == [1,0,0]
        cuentas.append(tuple(cuenta))
        frontera += Fraction(3*cuenta[1]+12*cuenta[2], 5*4**l)
    cola = Fraction(12,5)*(ancho/(1<<banda)+Fraction(4,3*4**banda))
    certificado = 1-frontera-cola
    assert certificado > Fraction(562,1000)
    print(f't={t}, ternas por longitud: {cuentas}.')
    print(f'Frontera={frontera}, cola≤{cola}, sin visita absoluta antes de D: '
          f'≥{certificado}, al menos {int(certificado*10**6)} por millón.')
