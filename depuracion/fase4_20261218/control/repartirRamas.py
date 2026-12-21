"""Tres conjuntos binarios por cabecera, netos de los prefijos previos."""
from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import Consulta, leer, escribir, LARGA, camino


class Profunda(Consulta):
    def __init__(self, args):
        super().__init__(args)
        self.tritos = args.tritos
        self.inicial = getattr(args, 'inicial', 10)
        self.hasta = getattr(args, 'hasta', 23)

    @lru_cache(maxsize=200000)
    def ganancia(self, z, k):
        if k == 10:
            p, d = self.tabla[z][:2]
            return 7863*p-4961*d
        if z % 3 == 0:
            return 0
        tope = 3**(k-1)
        mejor = 0
        for i in range(1 if z % 3 == 2 else 2, (3**k).bit_length(), 2):
            y = ((z << i)-1)//3
            mejor = max(mejor, 7863-4961*i+self.ganancia(y % tope, k-1))
        return mejor

    def cifras(self, j, w):
        if 23 <= j < self.hasta:
            return min(self.inicial, w)
        return max(10, min(w-58, self.tritos))

    def prefijo(self, x, j, modo):
        if (j <= 68 or self.tritos == 10) and self.inicial == 10:
            return super().prefijo(x, j, modo)
        ruta, pesos = camino(x, j)
        f = 0 if modo == 0 else 1+(modo-1) % 2
        for h in range(16, j):
            z, w = ruta[h], pesos[h]
            k = self.cifras(h, w)
            m = 3**k
            s = 7863*w-4961*h
            if s <= 0 or (s < 2902*k and self.ganancia(z % m, k) > s):
                return 0
            f |= int(s <= 7863)
            if f == 3:
                return 0
            if z % 3 == 1:
                if f & (1 << (z % 2)):
                    return 0
                f = 0
            if z % 2:
                if s+7863 < 2902*(k+1):
                    if self.ganancia((3*z+1) % (3*m), k+1) > s+7863:
                        return 0
                    if self.ganancia((3*z+2) % (3*m), k+1) > s+7863:
                        f |= 2
                if s-4961 < 2902*k and self.ganancia((z//2) % m, k) > s-4961:
                    f |= 1
                if f == 3:
                    return 0
            elif s <= 4961:
                return 0
        z, w = ruta[j], min(pesos[j], 258)
        k = self.cifras(j, w)
        m = 0 if not f else f+(2 if z % 3 == 1 else 0)
        clave = j, w, z % 3**k, 2*m
        self.pedidos.add(clave)
        return self.sumas[clave] if self.sumas else 0


def pruebas(args):
    q = Profunda(args)
    tabla = {a['binario']: a for a in leer(args.evidencia/'avisos.csv')}
    parejas = defaultdict(list)
    assert sha256(args.pares.read_bytes()).hexdigest() == (args.evidencia/'pares34.sha256').read_text().strip()
    with args.pares.open(encoding='utf-8') as f:
        for l in f:
            x, y = map(int, l.split())
            assert 0 < y < x < 2**34
            if x % 65536 != LARGA:
                parejas[x % 65536].append(x)
    binarias = defaultdict(set)
    mixtas = {}
    for v in leer(args.evidencia/'sociosMinimos.csv'):
        r = v['padre']
        x, j = v['origen'], v['j']
        if v['tritos'] == 0:
            if j < 34:
                assert not q.prefijo(x, j, tabla[r % 65536]['modo'])
            else:
                binarias[r % 65536].add((j, x))
        else:
            assert r not in mixtas and j < 34
            mixtas[r] = (j, x % 2**j)
    assert len(mixtas) == 21
    partes = {r: [0]*3 for r in mixtas}
    cabeceras = {}
    for x, fila in tabla.items():
        if x == LARGA:
            # La salida 00 ya se prohíbe en F4-229.
            valor = fila['nuevas_abiertas']
            if args.tritos > 10 and args.respuestas:
                valor = int(args.larga.read_text())
                assert 0 < valor <= fila['nuevas_abiertas']
            cabeceras[x] = [valor, valor, 0]
            continue
        z, w, m = (fila[k] for k in ('resto', 'peso', 'modo'))
        izq = 1 if z % 3 == 2 else 3
        assert m == 0 or m == izq
        resultado = [0]*3
        # Las etiquetas 1 y 2 impiden respectivamente los signos 0 y 1.
        for b in range(3):
            if b and m:
                if b == 1:
                    resultado[b] = resultado[0]
                    for r, v in partes.items():
                        if r % 65536 == x:
                            v[b] = v[0]
                continue
            modo = m if b == 0 else izq+b-1
            total = q.cuenta(16, w, z, 2*modo)
            retirados = [(34, u, q.prefijo(u, 34, modo)) for u in parejas[x]]
            marcadas = []
            for j, u in sorted(binarias[x]):
                if any(u % 2**i == v for i, v, _ in marcadas):
                    continue
                assert u % 2**34 not in parejas[x]
                marcadas.append((j, u, q.prefijo(u, j, modo)))
            retirados.extend(marcadas)
            total -= sum(c for _, _, c in retirados)
            resultado[b] = total
            for r, (j, u) in mixtas.items():
                if r % 65536 != x:
                    continue
                if j <= 16:
                    partes[r][b] = total
                else:
                    libres = q.prefijo(u, j, modo)
                    libres -= sum(c for _, v, c in retirados if v % 2**j == u)
                    partes[r][b] = libres
                    assert 0 <= libres <= total
        if args.respuestas:
            if args.tritos == 10:
                assert resultado[0] == fila['nuevas_abiertas']
            assert resultado[0] <= fila['nuevas_abiertas']
            assert max(resultado) == resultado[0] and min(resultado) >= 0
        cabeceras[x] = resultado
    if not args.respuestas:
        with args.pedidos.open('w', encoding='utf-8') as f:
            for clave in sorted(q.pedidos, reverse=True):
                print(*clave, file=f)
        print('Consultas', len(q.pedidos))
        return
    assert q.pedidos == set(q.sumas)
    for fila in leer(args.evidencia/'visitasMixtas.csv'):
        if args.tritos == 10:
            assert partes[fila['padre']][0] == fila['binarias']
        assert partes[fila['padre']][0] <= fila['binarias']
    escribir(args.salida/'ramasBinarias.csv', 'binario libre izquierda derecha',
             ((x, *v) for x, v in cabeceras.items()))
    escribir(args.salida/'ramasMixtas.csv', 'padre libre izquierda derecha',
             ((x, *v) for x, v in partes.items()))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('inversas', 'pares', 'evidencia', 'pedidos', 'salida'):
        p.add_argument('--'+campo, type=Path, required=True)
    p.add_argument('--respuestas', type=Path)
    p.add_argument('--tritos', type=int, choices=(10, 11, 12, 13), default=10)
    p.add_argument('--larga', type=Path)
    pruebas(p.parse_args())
