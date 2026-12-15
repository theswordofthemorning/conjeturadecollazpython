"""Clases ternarias de mejoras por peso efectivo, con d libre."""
from argparse import ArgumentParser
from array import array
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

from control_potencias import directa
from control_progresion import forma, palabra
from control_reserva import por_pares


def origenes(tope):
    limite = 3**tope//2**tope
    excesos = array('h', [0])*(limite+1)
    contraste = array('h', [0])*(limite+1)
    contraste[2] = -1
    for w in range(2, limite+1):
        x, p = w, 0
        while x >= w:
            if x % 2:
                x = (3*x+1)//2
                p += 1
            else:
                x //= 2
                p -= 1
        excesos[w] = p+excesos[x]
        # El caso 2 vuelve a sí mismo en dos pasos. A partir de 3
        # se baja por parejas de pasos hasta una entrada ya resuelta.
        if w > 2:
            y, q = w, 0
            while y >= w:
                i = y % 4
                y = ((1, 3, 3, 9)[i]*y+(0, 1, 2, 5)[i])//4
                q += (-2, 0, 0, 2)[i]
            contraste[w] = q+contraste[y]
        assert contraste[w] == excesos[w]
        d = excesos[w]-2
        if d < 0 or (w+pow(2, d, 3)) % 3 != 2:
            continue
        r = min(d+1, tope)
        if (w << r) <= 3**r:
            assert por_pares(w) == d+2
            yield d, w


def inversa(d, w, tope):
    # c/3^r parte de -w. Si sigue siendo no positivo y ni siquiera
    # todos los impares disponibles permiten cruzar, se descarta la rama.
    casos = set()

    def recorre(c, r, t):
        if c > 0:
            for C, D in ((c+2*3**r, r+1), (c-2*3**(r-1), r-1)):
                if max(D, r) <= tope and palabra(C, D) is not None:
                    casos.add((w, t, r, c, D))
        if t == d+1:
            return
        n = min(d+1-t, tope-r)
        if c <= 0 and (3**r-c)*2**n >= 3**(r+n):
            return
        if r < tope:
            recorre(2*c+3**r, r+1, t+1)
        recorre(2*c, r, t+1)

    recorre(1-2*w, 1, 1)
    return casos


def hacia_delante(d, w, tope):
    # Extender cada prefijo poniendo los impares restantes al final
    # maximiza el término aditivo a longitud y peso fijos.
    casos = set()

    def completa(t, r, quedan, faltan, a, minimo):
        maximo = a*3**faltan+(3**faltan-2**faltan)*2**(t-faltan)
        if maximo < minimo:
            return
        if faltan != quedan and faltan != 1:
            completa(t, r, quedan-1, faltan, a, minimo)
            completa(t, r, quedan-1, faltan-1, 3*a+2**(t-quedan), minimo)
            return
        # El último sitio debe ser impar. En ambos casos sólo queda
        # una prolongación y su valor alcanza el máximo.
        c = maximo-(w << t)
        if r < tope and forma(c+2*3**r, r+1):
            casos.add((w, t, r, c, r+1))
        if forma(c-2*3**(r-1), r-1):
            casos.add((w, t, r, c, r-1))

    for t in range(1, d+2):
        for r in range(1, min(t, tope)+1):
            completa(t, r, t, r, 0, 3**r-2**(r+1)+(w << t))
    return casos


def clase(d, caso):
    w, t, r, c, D = caso
    g = max(r, D)
    base = c if r > D else c+2*3**r
    m = 3**(g+1)
    objetivo = (base+2*3**g)*pow(2, d-t, m) % m
    # 4^k se determina en las unidades que valen 1 módulo tres.
    k, x, y, paso = 0, 1, 4, 1
    for _ in range(g):
        for _ in range(3):
            if (x-objetivo) % (9*paso) == 0:
                break
            x = x*y % m
            k += paso
        else:
            raise AssertionError((d, caso))
        y = pow(y, 3, m)
        paso *= 3
    assert 0 <= k < paso and pow(4, k, m) == objetivo
    return g, k


def certificado(g, k, d, caso):
    w, t, r, c, D = caso
    assert g == r == D+1
    posiciones = palabra(c-2*3**D, D)
    L = max(t, posiciones[-1]+1)
    # Representante de la palabra que además cumple z≡2 módulo 3.
    z = (-c*pow(3**r, -1, 2**L)) % 2**L
    z += (2**L)*(((2-z)*pow(2, -L, 3)) % 3)
    b, resto = divmod(3**r*z+c, 2**L)
    j = 2*k-d+t
    assert resto == 0 and 0 < z and z % 3 == 2
    assert 1 <= t <= L <= j <= 2*k+1 and j-L < 2**64
    assert pow(2, j-L, 3**(g+1)) == b
    assert directa(3*z+2, L) == (b, D)
    assert directa(z, t-1)[0] % 2 == 1
    assert directa(z, t) == (w+2**(L-t)*b, r)
    h, y = 0, w
    while y > 1:
        y = y//2 if y % 2 == 0 else (3*y+1)//2
        h += 1
    assert h <= 2*k-d
    assert 2*directa(w, h)[1] == h+d+2
    return k, g, d, t, L, z, w, h


def literal(fila):
    return '⟨'+','.join(map(str, fila))+'⟩'


def tabla(filas):
    lineas = ['/- Generado por control_peso_potencias.py. Cada fila da',
              '   k inicial, g, d, t, L, z base, w y primera llegada desde w. -/',
              'import CertificaPeso', 'namespace Tritonas.Pesos',
              'open TresMarcas.Ultimo TresMarcas.Ultimo.Potencias', '',
              'set_option maxRecDepth 8000', 'set_option maxHeartbeats 50000000', '']
    partes = []
    pruebas = []
    for i in range(0, len(filas), 100):
        nombre = f'grupo{i//100}'
        partes.append(nombre)
        pruebas.append('control'+nombre)
        lineas.append(f'def {nombre} : List Fila := [')
        lineas.extend('  '+literal(f)+',' for f in filas[i:i+100])
        lineas[-1] = lineas[-1][:-1]+']'
        lineas.extend(['', f'theorem {pruebas[-1]} : {nombre}.all valida = true := by',
                       '  decide +kernel', ''])
    menor = min(filas)
    k, g = menor[:2]
    expresion = f'{2*k+1}+{2*3**g}*n'
    prueba = (['  simp only [datos,List.all_append,'+','.join(pruebas)+',Bool.and_true]']
              if len(partes) > 1 else ['  exact controlgrupo0'])
    lineas.extend(['def datos := '+' ++ '.join(partes), '',
                   'theorem control : datos.all valida = true := by', *prueba, '',
                   f'theorem cantidad : datos.length = {len(filas)} := by decide +kernel', '',
                   'theorem todas {f : Fila} (hf : f ∈ datos) (n : Nat) :',
                   '    ∃ x, Patron (f.k+3^f.g*n) x (f.j+2*(3^f.g*n)) f.g f.d :=',
                   '  serieFila (List.all_eq_true.mp control _ hf) n', '',
                   'theorem ejemplo (n : Nat) :',
                   f'    Mejora ({expresion}) (2^({expresion})) := by',
                   f'  have c : valida {literal(menor)} = true := by decide +kernel',
                   '  obtain ⟨x,p⟩ := serieFila c n',
                   '  have a := implica p.1',
                   f'  change Mejora (2*({k}+3^{g}*n)+1) (2^(2*({k}+3^{g}*n)+1)) at a',
                   f'  rwa [show 2*({k}+3^{g}*n)+1={expresion} by omega] at a', '',
                   '#print axioms control', '#print axioms cantidad',
                   '#print axioms todas', '#print axioms ejemplo', 'end Tritonas.Pesos', ''])
    return '\n'.join(lineas)


def verificar(tope, salida):
    origen = list(origenes(tope))
    patrones = []
    for d, w in origen:
        casos = inversa(d, w, tope)
        assert casos == hacia_delante(d, w, tope)
        for caso in casos:
            g, k = clase(d, caso)
            patrones.append((g, k, d, caso))
    print('Tope, cota de w, orígenes, d máximo inicial y patrones',
          tope, 3**tope//2**tope, len(origen), max(d for d, _ in origen), len(patrones))
    orientacion = Counter(c[2]-c[4] for _, _, _, c in patrones)
    print('Cruzados y directos', orientacion[1], orientacion[-1])
    defectos = Counter(d for _, _, d, _ in patrones)
    print('Patrones con d≤32, d=33 y d=34', sum(defectos[d] for d in range(33)),
          defectos[33], defectos[34])
    print('g, patrones, nuevas clases, clases acumuladas, densidad')
    clases = {}
    total = Fraction(0)
    ordenados = sorted(patrones)
    for g in range(1, tope+1):
        anteriores = len(clases)
        vistos = 0
        for i, k, d, caso in ordenados:
            if i != g:
                continue
            vistos += 1
            if any((m, k % 3**m) in clases for m in range(1, g+1)):
                continue
            clases[g, k] = (d, caso)
            total += Fraction(1, 3**g)
        if vistos:
            print(g, vistos, len(clases)-anteriores, len(clases), total)
    # Contraste por extremos en el orden de los dígitos ternarios invertido.
    intervalos = []
    for g, k, d, caso in patrones:
        a = sum((k//3**i % 3)*3**(tope-i-1) for i in range(g))
        intervalos.append((a, a+3**(tope-g)))
    fin = cubiertos = 0
    for a, b in sorted(intervalos):
        cubiertos += max(0, b-max(a, fin))
        fin = max(fin, b)
    assert Fraction(cubiertos, 3**tope) == total
    filas = [certificado(g, k, d, c) for (g, k), (d, c) in clases.items()]
    print('Menor k, g, d, t, L, z base, w y fecha', *min(filas))
    print('Longitud máxima de bloque, d máximo y llegada máxima',
          max(f[4] for f in filas), max(f[2] for f in filas), max(f[7] for f in filas))
    if tope == 34:
        assert len(patrones) == 415 and len(clases) == 230 and total == Fraction(1808, 3**34)
    if tope == 36:
        assert len(patrones) == 7009 and orientacion[-1] == 28
        assert len(clases) == 2396 and total == Fraction(19348, 3**36)
        assert min(defectos) == 33 and defectos[33] == 4 and defectos[34] == 0
        assert min(filas)[0] == 2034960286961
        assert all(g == 36 and any((i, k % 3**i) in clases for i in range(1, g))
                   for g, k, _, (_, _, r, _, D) in patrones if D > r)
    fuente = tabla(filas).encode('utf-8')
    salida.write_bytes(fuente)
    print('SHA-256 de la fuente Lean', sha256(fuente).hexdigest())


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--peso', type=int, required=True)
    opciones.add_argument('--salida', type=Path, required=True)
    args = opciones.parse_args()
    if not 29 <= args.peso <= 36:
        opciones.error('La tabla de certificados cubre los pesos de 29 a 36')
    verificar(args.peso, args.salida)
