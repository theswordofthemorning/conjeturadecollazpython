"""Clasificación de las mejoras directas hasta peso efectivo 38."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

from control_peso_potencias import clase, literal, origenes
from control_potencias import directa
from control_progresion import forma, palabra


def desde_corte(d, w, tope):
    salida = set()

    def agrega(c, r, t):
        m = 3**r
        if c > 0 and palabra(c+2*m, r+1) is not None:
            salida.add((w, t, r, c, r+1))
        if t == d+1:
            return
        n = min(d+1-t, tope-r)
        if c <= 0 and (m-c)*2**n >= m*3**n:
            return
        if r < tope:
            agrega(2*c+m, r+1, t+1)
        agrega(2*c, r, t+1)

    agrega(1-2*w, 1, 1)
    return salida


def desde_inicio(d, w, tope):
    salida = set()

    def completa(t, r, quedan, faltan, a):
        b = 3**faltan
        c = a*b+(b-2**faltan)*2**(t-faltan)-w*2**t
        if c < 3**r-2**(r+1):
            return
        if faltan == 1 or faltan == quedan:
            if forma(c+2*3**r, r+1):
                salida.add((w, t, r, c, r+1))
            return
        completa(t, r, quedan-1, faltan, a)
        completa(t, r, quedan-1, faltan-1, 3*a+2**(t-quedan))

    for t in range(1, d+2):
        for r in range(1, min(t, tope)+1):
            completa(t, r, t, r, 0)
    return salida


def salida(d, caso):
    w, t, r, c, g = caso
    C = c+2*3**r
    # Se fija el resto binario de z y la condición z≡2 módulo tres.
    for l in range(1, 14):
        z = (-C*pow(3**g, -1, 2**l)) % 2**l
        z += 2**l*((2-z)*pow(2, -l, 3) % 3)
        u, p = directa(z, l)
        y, q = directa(3*z+2, l)
        if u == 3*y+2 and p == q+2 and y % 3 == 2:
            assert l < t and q >= 1 and r-q <= 36
            return 'ordinario', l, q, z
    # El tramo de razón nueve se toma con dos bits de precisión adicional.
    for l in (11, 12):
        z = (-C*pow(3**g, -1, 2**(l+2))) % 2**(l+2)
        z += 2**(l+2)*((2-z)*pow(2, -l-2, 3) % 3)
        u, p = directa(z, l)
        y, q = directa(3*z+2, l)
        if u == 9*y+8 and p == q+3 and y % 12 == 8:
            assert l+2 <= t and q == 3 and r-q == 34
            return 'intermedio', l, q, z
    raise AssertionError((d, caso))


def fila(g, k, d, caso):
    w, t, r, c, D = caso
    C = c+2*3**r
    assert g == D == r+1
    L = max(t, palabra(C, D)[-1]+1)
    z = (-C*pow(3**g, -1, 2**L)) % 2**L
    z += 2**L*((2-z)*pow(2, -L, 3) % 3)
    j = 2*k-d+t
    b, resto = divmod(3**g*z+C, 2**L)
    assert resto == 0 and 0 < z and z % 3 == 2
    assert 1 <= t <= L <= j <= 2*k+1 and j-L < 2**64
    assert pow(2, j-L, 3**(g+1)) == b
    assert directa(z, L) == (b, D)
    assert directa(3*z+2, t-1)[0] % 2 == 1
    assert directa(3*z+2, t) == (w+2**(L-t)*b, r)
    h, y = 0, w
    while y > 1:
        y = y//2 if y % 2 == 0 else (3*y+1)//2
        h += 1
    assert h <= 2*k-d and 2*directa(w, h)[1] == h+d+2
    return k, g, d, t, L, z, w, h


def tabla(filas):
    lineas = ['/- Generado por control_orden_directo.py. -/', 'import CertificaDirecto',
              'namespace Tritonas.Pesos', 'set_option maxRecDepth 8000',
              'set_option maxHeartbeats 50000000', '']
    grupos = []
    pruebas = []
    for i in range(0, len(filas), 100):
        nombre = f'lote{i//100}'
        grupos.append(nombre)
        pruebas.append(f'valido{i//100}')
        lineas.append(f'def {nombre} : List Fila := [')
        lineas.extend('  '+literal(f)+',' for f in filas[i:i+100])
        lineas[-1] = lineas[-1][:-1]+']'
        lineas.extend([f'theorem {pruebas[-1]} : {nombre}.all validaDirecta = true := by',
                       '  decide +kernel', ''])
    lineas.extend(['def ordenadas := '+' ++ '.join(grupos), '',
                   'theorem todasValidas : ordenadas.all validaDirecta = true := by',
                   '  simp only [ordenadas,List.all_append,'+','.join(pruebas)+',Bool.and_true]',
                   f'theorem numero : ordenadas.length = {len(filas)} := by decide +kernel', '',
                   'theorem todasEnOrden {f : Fila} (h : f ∈ ordenadas) (n : Nat) :',
                   '    ∃ x, Directo (f.k+3^f.g*n) x (f.j+2*(3^f.g*n)) f.g f.d :=',
                   '  serieDirecta (List.all_eq_true.mp todasValidas _ h) n', '',
                   '#print axioms todasValidas', '#print axioms numero',
                   '#print axioms todasEnOrden', 'end Tritonas.Pesos', ''])
    return '\n'.join(lineas)


def tabla_rutas(rutas):
    lineas = ['/- Generado por control_orden_directo.py. -/', 'import ReduceDirecto',
              'namespace Tritonas.Pesos', '', 'def rutas : List Ruta := [']
    for tipo, l, q, z in rutas:
        m = 1 if tipo == 'ordinario' else 4
        lineas.append(f'  ⟨{l}, {z}, {q}, {m}⟩,')
    lineas[-1] = lineas[-1][:-1]+']'
    lineas.extend(['', 'set_option maxHeartbeats 2000000',
                   'theorem controlRutas : rutas.all validaRuta = true := by decide +kernel',
                   '', 'theorem reduce {a : Ruta} (h : a ∈ rutas) {k j g d : Nat} (n : Nat)',
                   '    (hg : 36≤g) (gt : g≤38)',
                   '    (p : Directo k (a.z+2^a.l*(3*(a.m*n))) j g d) :',
                   '    ∃ y, Cruzado k y (j-a.l) (g-(a.q+1)) d ∧ g-(a.q+1)≤36 ∧ j-a.l<j :=',
                   '  porRuta (List.all_eq_true.mp controlRutas _ h) n hg gt p', '',
                   '#print axioms controlRutas', '#print axioms reduce', 'end Tritonas.Pesos', ''])
    return '\n'.join(lineas)


def verificar(G, archivo, archivo_rutas):
    origen = list(origenes(G-1))
    patrones = []
    for d, w in origen:
        a = desde_corte(d, w, G-1)
        assert a == desde_inicio(d, w, G-1)
        for caso in a:
            g, k = clase(d, caso)
            patrones.append((g, k, d, caso, salida(d, caso)))
    assert min(g for g, *_ in patrones) == 36
    rutas = sorted({v for *_, v in patrones})
    assert len(rutas) == 24
    for g, k, d, caso, (tipo, l, q, z) in patrones:
        w, t, r, c, D = caso
        m = 1 if tipo == 'ordinario' else 4
        assert 0 < z < 3*m*2**l and z % 3 == 2
        assert (3**g*z+c+2*3**r) % (m*2**l) == 0 and m*2**l <= 2**t
        # Comprobar la inclusión por la ecuación de la clase cruzada.
        y = directa(3*z+2, l)[0]
        A = 2**l*y-3**q*(3*z+2)
        anterior, resto = divmod(c-3**(r-q)*A, 2**l)
        assert resto == 0 and palabra(anterior-2*3**(r-q-1), r-q-1) is not None
        assert clase(d, (w, t-l, r-q, anterior, r-q-1)) == (r-q, k % 3**(r-q))
    archivo_rutas.write_bytes(tabla_rutas(rutas).encode('utf-8'))
    print('Peso, cota w, orígenes, patrones', G, 3**(G-1)//2**(G-1), len(origen), len(patrones))
    print('Menor t y mayor d', min(c[1] for _, _, _, c, _ in patrones),
          max(d for _, _, d, _, _ in patrones))
    print('Tipo y longitud de la salida',
          sorted(Counter(v[:2] for _, _, _, _, v in patrones).items()))
    print('g, patrones, clases nuevas, acumuladas, densidad, menor k')
    clases = {}
    restos = set()
    for g in range(36, G+1):
        inicial = len(clases)
        grupo = sorted(e for e in patrones if e[0] == g)
        for _, k, d, caso, _ in grupo:
            restos.update(range(k, 3**G, 3**g))
            if all((m, k % 3**m) not in clases for m in range(1, g+1)):
                clases[g, k] = fila(g, k, d, caso)
        total = sum(Fraction(1, 3**j) for j, _ in clases)
        assert total == Fraction(len(restos), 3**G)
        print(g, len(grupo), len(clases)-inicial, len(clases), total, min(clases.values())[0])
    assert len(patrones) == 1172 and len(clases) == 830 and len(restos) == 1392
    assert any((k+3**37) % 3**38 not in restos for k in restos)
    print('Menor fila', *min(clases.values()))
    print('Índices de las salidas por el intermedio',
          sorted(k for _, k, _, _, v in patrones if v[0] == 'intermedio'))
    fuente = tabla(list(clases.values())).encode('utf-8')
    archivo.write_bytes(fuente)
    print('SHA-256 de la fuente Lean', sha256(fuente).hexdigest())


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--peso', type=int, required=True, choices=[38])
    opciones.add_argument('--salida', type=Path, required=True)
    opciones.add_argument('--rutas', type=Path, required=True)
    args = opciones.parse_args()
    verificar(args.peso, args.salida, args.rutas)
