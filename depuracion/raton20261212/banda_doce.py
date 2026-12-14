"""Doce caminos para las unidades módulo tres y seis usando sólo índices impares."""

import argparse
from collections import deque
from pathlib import Path


# a*n+b dividido por c. Los seis primeros pasos no usan la hipótesis.
PASOS = ((4, -1, 1), (1, 1, 4), (3, 1, 4), (4, -1, 3),
         (2, 0, 3), (3, 0, 2), (2, 0, 1), (3, 0, 1), (1, 0, 2), (1, 0, 3))


def recuperar(padres, actual):
    camino = []
    while actual is not None:
        camino.append(actual)
        actual = padres[actual]
    return camino


def explorar(origen, fin, tope, permite):
    pendientes = deque([origen, fin])
    padres = {origen: None, fin: None}
    grupo = {origen: 0, fin: 1}
    while pendientes:
        actual = pendientes.popleft()
        a, b = actual
        for i, j, k in PASOS:
            c, u = divmod(a*i, k)
            e, v = divmod(b*i+j, k)
            if u or v or c > tope or e < 1:
                continue
            if j == 0 and min(i, k) == 1:
                if not permite(*min(actual, (c, e))):
                    continue
            vecino = (c, e)
            if vecino not in padres:
                padres[vecino] = actual
                grupo[vecino] = grupo[actual]
                pendientes.append(vecino)
            elif grupo[vecino] != grupo[actual]:
                camino = recuperar(padres, actual)[::-1]+recuperar(padres, vecino)
                return camino if grupo[actual] == 0 else camino[::-1]
    return None


def buscar(r, tope, modulo, impares):
    def permite(a, b):
        if impares:
            return a % 2 == 0 and b % 2 == 1 and a <= 256
        return 2 <= a <= 144
    camino = explorar((modulo, r), (modulo, r+1), tope, permite)
    if camino is None:
        raise ValueError(f"Sin camino en la búsqueda acotada para r={r}")
    return camino


def expresion(par):
    return f"({par[0]}*v+{par[1]})"


def prueba(p, q, impares):
    a, b = p
    c, e = q
    if (c, e) == (2*a, 2*b):
        return "dosImpar h" if impares else "dos h"
    if (c, e) == (3*a, 3*b):
        return "tresImpar h" if impares else "tres h"
    if (c, e) == (4*a, 4*b-1):
        return "menos"
    if (2*c, 2*e) == (3*a, 3*b):
        return f"cambio {expresion((a//2, b//2))}"
    if (4*c, 4*e) == (3*a, 3*b+1):
        return f"mas {expresion((a//4, (b-1)//4))}"
    return None


def validar(p, q, control):
    # Control separado en enteros. Los valores representan el impar 2a−1.
    if p > q:
        p, q = q, p
    if q == 2*p or q == 3*p:
        control(p)
        return
    def T(n):
        return n//2 if n % 2 == 0 else (3*n+1)//2
    x, y = 2*p-1, 2*q-1
    assert T(x) == y or T(T(y)) == x or T(T(T(y))) == T(x)


def generar(r, camino, impares, inferior, superior):
    inicio, fin = expresion(camino[0]), expresion(camino[-1])
    hipotesis, nombre = ("Impares", "impar") if impares else ("Hipotesis", "via")
    lineas = [f"theorem {nombre}{r} {{Y v : Nat}} (_hY : 0<Y) (h : {hipotesis} Y)",
              f"    (hl : {inferior}*Y≤{inicio}) (hu : {inicio}≤{superior}*Y) :",
              f"    Une {inicio} {fin} := by"]
    return lineas + traducir(camino, lambda p, q, regla: regla+" (by omega)", impares)


def traducir(camino, justificar, impares=False):
    lineas = []
    pasos = []
    for i, (p, q) in enumerate(zip(camino, camino[1:])):
        regla = prueba(p, q, impares)
        if regla is None:
            regla = prueba(q, p, impares)
            assert regla
            p, q = q, p
            pasos.append(f"h{i}.inv")
        else:
            pasos.append(f"h{i}")
        lineas.append(f"  have h{i} : Une {expresion(p)} {expresion(q)} := {justificar(p, q, regla)}")
    linea = pasos[-1]
    for paso in reversed(pasos[:-1]):
        linea = f"{paso}.encadena ({linea})"
    lineas.append("  exact "+linea)
    return lineas


def certificar(tope, destino, impares):
    lineas = ["import Banda", "", "namespace Banda", ""]
    if impares:
        modulo, inferior, superior = 24, 512, 768
        casos = range(3, 24, 4)
        nombre, lema, hipotesis, condicion = "impar", "tres_cuatro", "Impares", "n%4=3"
    else:
        modulo, inferior, superior = 18, 9, 48
        casos = [r for r in range(1, 18) if r % 3]
        nombre, lema, hipotesis, condicion = "via", "unidad", "Hipotesis", "n%3≠0"
    total = 0
    for r in casos:
        camino = buscar(r, tope, modulo, impares)
        assert (camino[0], camino[-1]) == ((modulo, r), (modulo, r+1))
        total += len(camino)-1
        for v in [0, 1, 2, 21, 22, 31, 32, 47, 1000, 2**80]:
            n = modulo*v+r
            for Y in {max(1, (n+superior-1)//superior), n//inferior}:
                if not 0 < Y or not inferior*Y <= n <= superior*Y:
                    continue
                valores = [a*v+b for a, b in camino]
                def control(p):
                    assert Y <= p <= (8192 if impares else 384)*Y
                    if impares:
                        assert p % 2 == 1

                for p, q in zip(valores, valores[1:]):
                    validar(p, q, control)
        print(f"{r:2}", " ".join(f"{a}v+{b}" for a, b in camino))
        lineas.extend(generar(r, camino, impares, inferior, superior)+[""])
    print(len(casos), "clases,", total, "pasos")
    lineas.extend([f"theorem {lema} {{Y n : Nat}} (hY : 0<Y) (h : {hipotesis} Y)",
                   f"    (hl : {inferior}*Y≤n) (hu : n≤{superior}*Y) (hn : {condicion}) : Une n (n+1) := by"])
    for r in casos:
        t = f"{modulo}*(n/{modulo})"
        lineas.extend([f"  by_cases e{r} : n%{modulo}={r}",
                       f"  · have a := {nombre}{r} (v:=n/{modulo}) hY h (by omega) (by omega)",
                       f"    rwa [show {t}+{r}=n by omega, show {t}+{r+1}=n+1 by omega] at a"])
    lineas.extend(["  omega", "", f"#print axioms {lema}", "end Banda"])
    destino.write_text("\n".join(lineas)+"\n", encoding="utf-8")


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("tope", type=int)
    opciones.add_argument("--lean", type=Path, required=True)
    opciones.add_argument("--impares", type=Path, required=True)
    args = opciones.parse_args()
    certificar(args.tope, args.lean, False)
    certificar(args.tope, args.impares, True)
