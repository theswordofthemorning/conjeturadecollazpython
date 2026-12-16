"""Control de uniformidad y censo en la progresión 30805 módulo 32768."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from contraste_huellas import ampliar, prefijo
from control_levantamiento import contrastar
from control_quince_doble import buscar, huella, t, valores
from ramas_peso import exigir, filas, hijo, marca


# Índice, primer plazo de apoyo por huellas, primera señal común y
# menor exponente que garantiza una señal en cada desplazamiento positivo.
CASOS = ((12253269, 40, 43, 42), (64125013, 45, 49, 48),
         (77363285, 53, 60, 60), (98236501, 46, 72, 71),
         (119863381, 42, 60, 60), (132839509, 44, 48, 47))
BORDE = (604731407530069, 135, 134)


def guardar(ruta, texto, generar):
    datos = texto.encode('ascii')
    if generar:
        ruta.write_bytes(datos)
    exigir(ruta.read_bytes() == datos, ruta)
    print(sha256(datos).hexdigest(), ruta.name, flush=True)


def indice(a):
    return 30805+32768*a


def registro(nombre, i, H, n, f, c, ambas):
    return dict(serie=nombre, fecha='2026-12-16', indice=i, plazo=H,
                total=n, formula=f, copa=c, ambas=ambas)


def sale(k, z):
    x, y = valores(k)
    return (2*(z+1) <= x or (z % 9 == 2 and z < x)
            or (z % 81 == 20 and z < y))


def clases_directas(d):
    # Para cada padre, recorrer los dos hijos reales con un bit alto.
    # Se examina la cola común, dejando fuera el caso especial de fecha cero.
    tipos = Counter()
    for a in range(2**(d-15)):
        resultados = {}
        for u in range(2):
            k = indice(a)+(2+u)*2**d
            z = 9*k+2
            for _ in range(15):
                z = t(z)
            antes = False
            for _ in range(15, d):
                antes |= sale(k, z)
                z = t(z)
            antes |= sale(k, z)
            resultados[z % 2] = (antes, sale(k, t(z)))
        exigir(set(resultados) == {0, 1}, (d, a))
        (b, par), (c, impar) = resultados[0], resultados[1]
        exigir(b == c, (d, a))
        tipos['previa' if b else (par, impar)] += 1
    return tuple(tipos[c] for c in ('previa', (True, True), (True, False),
                                     (False, True), (False, False)))


def clases(args):
    datos = []
    texto = ['d total previas ambas_nuevas solo_par solo_impar ninguna sin_garantia inferior superior']
    for fila in filas():
        d, n, antes, dos, par, impar, ninguna, pendientes, _, _ = fila
        exigir(n == antes+dos+pendientes, fila)
        texto.append(' '.join(map(str, fila)))
        if d <= 31:
            exigir(clases_directas(d) == fila[2:7], fila)
        if d <= 67:
            datos.append(registro('dos_ramas_peso', d, d+1, n, antes+dos+par,
                                  antes+dos+impar, antes+dos))
        if d in (20, 26, 42, 67, 135, 399):
            print('Clases', d, n, pendientes, flush=True)
    guardar(args.tabla, '\n'.join(texto)+'\n', args.generar)
    return datos


def primera(k, desde, limite):
    a = 9*k+2
    for i in range(limite+1):
        if i >= desde and sale(k, a):
            return i
        a = t(a)
    return None


def comprobar_minimo(k, fecha, d):
    exigir(k % 32768 == 30805 and primera(k, 15, fecha) == fecha, k)
    for m in (d-1, d):
        r = k % 2**m
        respuestas = [primera(r+w*2**m, 15, m+1) is not None for w in (2, 3)]
        exigir(all(respuestas) == (m == d), (k, m, respuestas))


def franja(h):
    H = 6*h//5
    corto = largo = 0
    por_indice = {}
    for a in range(2**(h-15), 2**(h-14)):
        k = indice(a)
        x, y = valores(k)
        p, q, r = 0, 2, 2
        primera_x = primera_y = None
        for i in range(H+1):
            izq, der = sale(k, x), sale(k, y)
            exigir(izq == marca(i, p, x) and der == marca(i, q, y), (k, i))
            if i < 15:
                exigir(izq == (a % 9 == 5 and i == 0) and not der, (k, i))
            if i >= 15:
                exigir(x == y and p == q and x % 81 == r, (k, i, r))
                r = hijo(r, y % 2)
            if izq and primera_x is None:
                primera_x = i
            if der and primera_y is None:
                primera_y = i
            p += x % 2
            q += y % 2
            x, y = t(x), t(y)
        exigir(primera_x == (0 if a % 9 == 5 else primera_y), (k, primera_x, primera_y))
        corto += primera_x is not None and primera_x <= h
        largo += primera_x is not None
        por_indice[k] = primera_x is not None
    n = len(por_indice)
    print('Franja', h, H, n, corto, largo, n-largo, flush=True)
    return registro('plazo_clase_peso', h, H, n, corto, largo, corto), por_indice


def positivo(fila, k, H):
    a, h, origen, l, lado, j, b = fila
    exigir(a == k and h == H and 0 <= l < k and 0 <= j <= H, fila)
    exigir({origen, lado} <= {0, 1}, fila)
    z = valores(l)[lado]
    for _ in range(j):
        z = t(z)
    exigir(b == z and b in huella(valores(k)[origen], H), fila)


def certificados(args):
    plazos = {k: F for k, F, _, _ in CASOS}
    if args.generar:
        filas = []
        for h in range(20, 27):
            for k in range(2**h+30805, 2**(h+1), 32768):
                filas.append(buscar(k, plazos.get(k, 6*h//5)))
        args.testigos.write_text(''.join(' '.join(map(str, f))+'\n' for f in filas),
                                 encoding='ascii')
    datos = [tuple(map(int, s.split())) for s in args.testigos.read_text().splitlines()]
    exigir(len(datos) == 4064, len(datos))
    for a, fila in enumerate(datos, 32):
        k = indice(a)
        positivo(fila, k, plazos.get(k, 6*(k.bit_length()-1)//5))
    print('Testigos', len(datos), sorted(Counter(f[5] for f in datos).items()), flush=True)
    print(sha256(args.testigos.read_bytes()).hexdigest(), args.testigos.name, flush=True)
    return {f[0]: f for f in datos}


def huellas(args, cert, h, simple):
    H = 6*h//5
    plazos = {k: F for k, F, _, _ in CASOS}
    cubiertas = 0
    for k, activo in simple.items():
        if k not in plazos:
            exigir(cert[k][1] == H, cert[k])
            cubiertas += 1
            continue
        F = plazos[k]
        exigir(not activo and H < F and cert[k][1] == F, (k, H, F))
        # Una ausencia en F-1 implica ausencia en todos los plazos menores.
        x, y = valores(k)
        hx, hy = (huella(a, F-1) for a in (x, y))
        exigir(hx == ampliar(prefijo(x, F-1)) and hy == ampliar(prefijo(y, F-1)), k)
        print('Ausencia', k, F-1, len(hx), len(hy), len(hx & hy), flush=True)
        contrastar(args, k, F-1, hx | hy, min(20, 2*(F-1)//5), False, True)
    si = sum(simple.values())
    return registro('huellas_clase_peso', h, H, len(simple), si, cubiertas, si)


def ejemplo():
    # Un ejemplo concreto de la familia separada por la regla del residuo 50.
    k = 98236501+2**63*128
    H = 6*(k.bit_length()-1)//5
    exigir(H == 84 and primera(k, 0, H) is None, (k, H))
    x, y = valores(k)
    for i in range(H+1):
        exigir(not sale(k, y), (k, i, y))
        if i == 62:
            exigir(x == y == 2330804534+2*3**42*128, (k, x, y))
            exigir(x % 81 == 50 and x % 2 == 0 and 2*x+1 < 81*k+20, x)
        x, y = t(x), t(y)
    fila = buscar(k, 62)
    positivo(fila, k, 62)
    print('Ejemplo de separacion', *fila, flush=True)


def ejecutar(args):
    ejemplo()
    for k, _, f, d in CASOS:
        comprobar_minimo(k, f, d)
    comprobar_minimo(*BORDE)
    cert = certificados(args)
    datos = clases(args)
    for h in range(20, 33):
        fila, clasificacion = franja(h)
        datos.append(fila)
        if h <= 26:
            datos.append(huellas(args, cert, h, clasificacion))
    exigir(len(datos) == 68, len(datos))
    texto = ''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in datos)
    guardar(args.cruce, texto, args.generar)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for nombre in ('bandas', 'corte', 'tabla', 'testigos', 'cruce'):
        parser.add_argument(nombre, type=Path)
    parser.add_argument('--generar', action='store_true')
    opciones = parser.parse_args()
    opciones.bandas = opciones.bandas.resolve()
    opciones.corte = opciones.corte.resolve()
    ejecutar(opciones)
