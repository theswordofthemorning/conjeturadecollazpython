"""Codex B sobre repartirRamas.py de Astra. Se leen todos los tritos desde la fecha 16."""
from functools import lru_cache
from inicioDesdeCero import Consulta, camino

class Profunda(Consulta):
    def __init__(self, args):
        super().__init__(args)
        self.tritos = args.tritos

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

    def prefijo(self, x, j, modo):
        if self.tritos == 10:
            return super().prefijo(x, j, modo)
        ruta, pesos = camino(x, j)
        f = 0 if modo == 0 else 1+(modo-1) % 2
        for h in range(16, j):
            z, w = ruta[h], pesos[h]
            k = (1 if w >= 256 else min(w, self.tritos))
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
        k = (1 if w >= 256 else min(w, self.tritos))
        m = 0 if not f else f+(2 if z % 3 == 1 else 0)
        clave = j, w, z % 3**k, 2*m
        self.pedidos.add(clave)
        return self.sumas[clave] if self.sumas else 0
