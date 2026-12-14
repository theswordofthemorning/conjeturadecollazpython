"""Sustituir reuniones de una familia por reuniones de otros restos."""

import argparse
from pathlib import Path

from banda_doce import explorar, expresion, traducir, validar


def permiso(p, m):
    return m % 5 in (0, 2, 3) if p else m % 5 != 0


def permite(p, a, b):
    if a % 4 == 0 and b % 4 == 1:
        return True
    return b > 0 and a % (2*(b & -b)) == 0 and a % 5 == 0 and permiso(p, b)


def buscar(p, tope, niveles):
    def condicion(a, b):
        return permite(p, a, b)

    pendientes = [(20, r) for r in range(3, 20, 4) if not permiso(p, r)]
    for nivel in range(niveles):
        nuevos = []
        for modulo, r in pendientes:
            inicio = (modulo, r)
            camino = explorar(inicio, (2*modulo, 2*r), tope*modulo, condicion)
            if camino:
                yield camino
            else:
                factor = 3 if nivel == 0 else 2
                nuevos.extend((modulo*factor, r+modulo*j) for j in range(factor))
        pendientes = nuevos
        if not pendientes:
            return
    raise ValueError(f"Faltan caminos en {pendientes}")


def justificar(inicio, fin, regla):
    if regla not in ("dos h", "tres h"):
        return regla+" (by omega)"
    a, b = inicio
    if a % 4 == 0 and b % 4 == 1:
        return "directa (by omega)"
    factor = b & -b
    t = factor.bit_length()-1
    u = expresion((a//factor, b//factor))
    return f"permitida h {t} {u} (by simp [Permiso] <;> omega)"


def validar_camino(p, camino):
    modulo, r = camino[0]
    for v in [0, 1, 2, 67, 2**80]:
        m = modulo*v+r
        for Y in {(m+32767)//32768, m//4}:
            assert 0 < Y and 4*Y <= m <= 32768*Y

            def control(a):
                if a % 4 == 1:
                    return
                while a % 2 == 0:
                    a = 3*(a//2)
                assert Y <= a <= 2359296*Y and permiso(p, a)

            valores = [a*v+b for a, b in camino]
            assert valores[0] == m and valores[-1] == 2*m
            for a, b in zip(valores, valores[1:]):
                validar(a, b, control)


def repartir(caminos, casos, modulo=20, anterior=1, resto=0):
    residuos = sorted({c[0][1] % modulo for c in caminos if c[0][1] % anterior == resto})
    prefijo = f"r{modulo}"
    metas = " ∨ ".join(f"m%{modulo}={r}" for r in residuos)
    tactica = "simp [Permiso] at hp; omega" if anterior == 1 else "omega"
    lineas = [f"have {prefijo} : {metas} := by {tactica}"]
    if len(residuos) > 1:
        lineas.append(f"rcases {prefijo} with "+"|".join([prefijo]*len(residuos)))
    for r in residuos:
        prueba = casos.get((modulo, r))
        if prueba is None:
            nuevo = modulo*(3 if modulo == 20 else 2)
            prueba = repartir(caminos, casos, nuevo, modulo, r)
        if len(residuos) > 1:
            lineas.append("· "+prueba[0])
            lineas.extend("  "+s for s in prueba[1:])
        else:
            lineas.extend(prueba)
    return lineas


def certificar(p, tope, niveles):
    caminos = list(buscar(p, tope, niveles))
    periodo = max(camino[0][0] for camino in caminos)
    for m in range(3, periodo, 4):
        assert sum(m % camino[0][0] == camino[0][1] for camino in caminos) == int(not permiso(p, m))
    residuos_x = set()
    for m in range(3, 20, 4):
        if permiso(p, m):
            x = (3*m-1)//4
            y = 9*x+2
            assert (9*y+2) % 15 == x % 15
            residuos_x.update([x % 15, y % 15])
    assert residuos_x == ({2, 5, 11} if p else {2, 5, 8, 14})
    print("Restos de x módulo 15", sorted(residuos_x))
    indice = str(p).lower()
    lineas, casos = [], {}
    for camino in caminos:
        validar_camino(p, camino)
        modulo, r = camino[0]
        print(indice, " ".join(f"{a}v+{b}" for a, b in camino))
        nombre = f"quita_{indice}_{modulo}_{r}"
        m = expresion(camino[0])
        doble = expresion(camino[-1])
        lineas.extend([f"theorem {nombre} {{Y v : Nat}} (h : Criba {indice} Y)",
                       f"    (hl : 4*Y≤{m}) (hu : {m}≤32768*Y) : Une {m} {doble} := by"])
        lineas.extend(traducir(camino, justificar)+[""])
        t = f"(m/{modulo})"
        casos[modulo, r] = [f"have a := {nombre} (v:={t}) h (by omega) (by omega)",
                            f"rwa [show {modulo}*{t}+{r}=m by omega,",
                            f"     show {2*modulo}*{t}+{2*r}=2*m by omega] at a"]
    print(len(caminos), "clases,", sum(len(q)-1 for q in caminos), "pasos")
    lineas.extend([f"theorem cubre_{indice} {{Y : Nat}} (h : Criba {indice} Y) : Impares (4*Y) := by",
                   "  intro m hm hl hu",
                   "  by_cases he : m%4=1",
                   "  · exact directa (by omega)",
                   f"  by_cases hp : Permiso {indice} m",
                   "  · exact h m hm (by omega) (by omega) hp"])
    lineas.extend("  "+s for s in repartir(caminos, casos))
    lineas.extend(["", f"#print axioms cubre_{indice}", ""])
    return lineas


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("tope", type=int)
    opciones.add_argument("niveles", type=int)
    opciones.add_argument("--lean", type=Path, required=True)
    args = opciones.parse_args()
    resultado = ["import BandaQuince", "", "namespace Banda", "",
                 "set_option maxHeartbeats 2000000", ""]
    for modo in [True, False]:
        resultado.extend(certificar(modo, args.tope, args.niveles))
    resultado.append("end Banda")
    args.lean.write_text("\n".join(resultado)+"\n", encoding="utf-8")
