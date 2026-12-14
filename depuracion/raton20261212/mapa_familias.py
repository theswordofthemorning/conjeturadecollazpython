"""Partición, certificación de las coberturas y subfamilias internas de MAPA_FAMILIAS.md."""

import argparse
import json
from collections import Counter
from pathlib import Path

from cotejar_tres_unos import caminar


# Propuestas de plazo mínimo para cada r=1,...,96. Se verifican ambos sentidos.
PLAZOS = (
    24, 19, 19, 20, 20, 20, 29, 10, 29, 10, 23, 21, 21, 24, 30, 10,
    17, 24, 24, 10, 10, 23, 23, 21, 21, 21, 28, 25, 25, 31, 33, 6,
    22, 18, 18, 18, 18, 18, 29, 10, 28, 10, 23, 17, 17, 24, 28, 10,
    18, 22, 22, 10, 10, 24, 24, 17, 23, 17, 29, 23, 23, 28, 33, 6,
    25, 18, 18, 16, 16, 16, 27, 10, 29, 10, 25, 19, 19, 23, 29, 10,
    18, 25, 25, 10, 10, 24, 24, 18, 24, 18, 31, 25, 25, 29, 35, 11,
)


def base(r):
    # Para r=96 basta la mitad impar de los índices. En el resto se usan todos.
    inicial = 6 if r == 96 else 5
    p, s = caminar(r, inicial)
    return inicial, p, 3**(s+1)


def explorar(r, limite, hojas):
    """Refinar las cifras del destino y extender por bloques los caminos inversos."""
    inicial, p, q = base(r)
    assert 0 < p < q and p % 3
    h = limite-inicial
    if h < 0:
        return 1

    def recorrer(y, modulo, estados):
        siguientes = []
        mejor = None
        for t, w in estados:
            if w % 3 == 0:
                continue
            for i in range(t, h+1):
                if w % q == p:
                    k = ((w-p)//q) * (2 if r == 96 else 1)
                    candidato = (i+inicial, k)
                    if mejor is None or candidato < mejor:
                        mejor = candidato
                    break
                if mejor is None and i < h and w % 3 == 2:
                    siguientes.append((i+1, (2*w-1)//3))
                w *= 2
        if mejor is not None:
            hojas[y, modulo] = mejor
            return None
        if not siguientes:
            return y
        for cifra in range(3):
            # Tras la nueva inversión impar queda de nuevo una diferencia múltiplo de q.
            hijos = [(j, w+2**j*cifra*(q//3)) for j, w in siguientes]
            fallo = recorrer(y+modulo*cifra, 3*modulo, hijos)
            if fallo is not None:
                return fallo
        return None

    for y in range(1, q):
        if y % 3:
            fallo = recorrer(y, q, [(0, y)])
            if fallo is not None:
                return fallo
    return None


def verificar_hojas(r, limite, hojas):
    """Reconstruir sólo por iteración directa. Cubrir las dos raíces ternarias."""
    def visitar(y, modulo, d):
        if (y, modulo) in hojas:
            j, k = hojas[y, modulo]
            m = r+96*k
            assert 5 <= j <= limite and m > 0
            assert caminar(m, j) == (y, d-1)
            for t in (1, 2, 10**30+1):
                vecino = m + 2**j*3*t
                assert vecino % 96 == r % 96
                assert caminar(vecino, j) == (y+modulo*t, d-1)
            return 1
        assert d < 1+limite
        return sum(visitar(y+i*modulo, 3*modulo, d+1) for i in range(3))

    assert sum(visitar(y, 3, 1) for y in (1, 2)) == len(hojas)


def visitantes(y, limite):
    """Inversión sin agrupar, incluidos todos los caminos cortos y los múltiplos de 3."""
    resultado = {}
    nivel = [y]
    for j in range(limite+1):
        nuevo = []
        for z in nivel:
            r = (z-1) % 96+1
            resultado[r] = min(resultado.get(r, (j, z)), (j, z))
            nuevo.append(2*z)
            if z % 3 == 2:
                nuevo.append((2*z-1)//3)
        if len(resultado) == 96:
            break
        nivel = nuevo
    return resultado


def inferior(r, limite):
    """Buscar y comprobar un sitio con mínimo exactamente igual a limite."""
    fallo = explorar(r, limite-1, {})
    assert fallo is not None
    # Evitar una reunión anterior al prefijo de 5 pasos conservando todas las cifras usadas.
    for i in range(32):
        y = fallo + 3**(limite+1)*i
        if any((y-caminar(r, j)[0]) % (2**(5-j)) == 0 for j in range(5)):
            continue
        j, m = visitantes(y, limite)[r]
        assert j == limite and caminar(m, j)[0] == y and y % 3
        return y, m
    raise AssertionError(r)


def pares_internos():
    """En cada distancia, buscar el primer mismo sitio con el mismo peso."""
    reglas = []
    for g in range(1, 7):
        delta = 3**g
        for h in range(1, 16):
            buenos = [a for a in range(2**h) if caminar(a, h) == caminar(a+delta, h)]
            if buenos:
                print(f"g={g}, distancia={delta}, h={h}, clases iniciales={buenos}")
                reglas.append((h, buenos[0]))
                break
    assert len(reglas) == 6
    return reglas


def pareja(r, reglas):
    p, s = caminar(r, 5)
    h, w = reglas[s]
    k = (w-p)*pow(3, -s-1, 2**h) % 2**h
    j = h+5
    m = 96*k+r
    y, peso = caminar(m, j)
    assert caminar(m+96, j) == (y, peso)
    for i in (0, 1, 2, 10**30):
        a = m + 96*2**h*i
        b = a + 96
        assert caminar(a, j) == caminar(b, j) == (y+3**(peso+1)*i, peso)
    return k, j, y, peso


def categoria(r):
    if r % 2 == 0:
        return "par"
    if r % 4 == 1:
        return "cuarto"
    if r % 16 == 3:
        return "dieciseis"
    if r % 32 == 23:
        return "cambio"
    if r % 3 == 2:
        return "padre"
    return "base"


def emitir(archivo, r, limite, hojas):
    def arbol(y, modulo):
        if (y, modulo) in hojas:
            j, k = hojas[y, modulo]
            return f"(.hoja {k} {j})"
        hijos = [arbol(y+i*modulo, 3*modulo) for i in range(3)]
        sep = "\n  " if modulo < 81 else " "
        return "(.nodo"+sep+sep.join(hijos)+")"

    for y in (1, 2):
        nombre = f"tabla{r}_{y}"
        archivo.write(f"noncomputable def {nombre} : Tabla :=\n  {arbol(y, 3)}\n")
        archivo.write(f"theorem valida{r}_{y} : verifica {r} {limite} {nombre} {y} 1 = true := by decide +kernel\n")
    archivo.write(f"theorem caso{r} : Cubre {r} 35 := by\n"
                  f"  intro y hy\n"
                  f"  obtain ⟨k,j,h,e⟩ := cubre {r} {limite} _ _ valida{r}_1 valida{r}_2 y hy\n"
                  f"  exact ⟨k,j,by omega,e⟩\n\n")


def cierre(archivo):
    archivo.write("theorem mapa : Mapa := by\n  intro r hr hs\n  have h : ")
    archivo.write(" ∨ ".join(f"r = {i}" for i in range(1, 97)))
    archivo.write(" := by omega\n  rcases h with "+" | ".join(["h"]*96)+"\n")
    for r in range(1, 97):
        archivo.write(f"  · rw [h]; exact caso{r}\n")
    archivo.write("""
theorem todas (n : Nat) (hn : 0 < n) :
    ∃ i, ∀ r, 1 ≤ r → r ≤ 96 →
      ∃ k j, j ≤ 35 ∧ iterar j (familia r k) = iterar i n := simultaneo mapa n hn

theorem cualquiera (r : Nat) (hr : 1 ≤ r) (hs : r ≤ 96) :
    Collatz ↔ Vecinos r := criterio r hr hs mapa

end MapaFamilias
#print axioms MapaFamilias.todas
#print axioms MapaFamilias.cualquiera
""")


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--lean", type=Path, required=True)
    argumentos.add_argument("--datos", type=Path, required=True)
    opciones = argumentos.parse_args()
    if not __debug__:
        raise ValueError("Se requieren las aserciones de Python")
    assert len(PLAZOS) == 96
    reglas = pares_internos()
    tabla = []
    print("r tipo plazo sitio_extremo visitante hojas indice_interno pasos sitio peso")
    with opciones.lean.open("w", encoding="utf-8") as archivo:
        archivo.write("""/- Generado con mapa_familias.py -/
import MapaFamilias
namespace MapaFamilias
open Salidas
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000
""")
        for r, limite in enumerate(PLAZOS, 1):
            hojas = {}
            assert explorar(r, limite, hojas) is None
            verificar_hojas(r, limite, hojas)
            y, m = inferior(r, limite)
            k, j, z, s = pareja(r, reglas)
            fila = [r, categoria(r), limite, y, m, len(hojas), k, j, z, s]
            print(*fila, flush=True)
            tabla.append(fila)
            emitir(archivo, r, limite, hojas)
        cierre(archivo)
    assert visitantes(7066555, 35)[95] == (35, 16921496351)
    assert visitantes(162385, 28)[27] == (28, 246065979)
    assert visitantes(41, 19)[7] == (19, 3271)
    print("Hojas", sum(f[5] for f in tabla))
    print("Tipos", dict(Counter(f[1] for f in tabla)))
    assert [f[0] for f in tabla if f[1]=="base"] == [7,15,27,31,39,43,63,75,79,91]
    opciones.datos.write_text(json.dumps(tabla, ensure_ascii=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    ejecutar()
