"""R603–605. Genera las dos pruebas por residuos. Con --lean imprime la fuente.
El modo normal coteja la fuente registrada e informa la partición.
"""
from collections import Counter
from functools import cache
from pathlib import Path
import sys


@cache
def mejor(k, r):
    """Maximiza 7w-3d con hasta k pasos impares por detrás de r."""
    if not k:
        return (0, 0, 0), ()
    p = 3**k
    salida = (0, 0, 0), ()
    # Tras gastar a pasos en el primer retorno impar, la ganancia
    # restante no supera 4(k-1). Si 3a>4k+3 no mejora al tramo vacío.
    for a in range(1, (4*k+3)//3+1):
        z = (2**a*r-1)
        if z % 3 or z % 9 == 0:
            continue
        (g, w, d), pasos = mejor(k-1, (z//3) % p)
        clave = (g+7-3*a, w+1, d+a)
        if clave > salida[0]:
            salida = clave, (a,)+pasos
    return salida


def origen(r, pasos):
    v = r
    for a in pasos:
        v, resto = divmod((v << a)-1, 3)
        assert not resto and v % 3
    x, w = v, 0
    for i in range(sum(pasos)):
        w += x % 2
        x = (3*x+1)//2 if x % 2 else x//2
    assert x == r and w == len(pasos)
    return v


def tabla(r, k, datos):
    # r es el resto módulo 3^(k+1). Se conserva un trito para exigir
    # que el origen permita seguir retrocediendo.
    assert k <= 15
    (g, w, d), pasos = mejor(k, r)
    if w:
        x = origen(r, pasos)
        assert w <= k and 0 < d <= 35 and 0 <= g == 7*w-3*d
        datos.append((k+1, r, x, pasos))
        return f"(fin {x} {d})"
    hijos = [tabla(r+j*3**(k+1), k+1, datos) for j in range(3)]
    if sum(map(len, hijos)) < 82:
        return "(rama "+" ".join(hijos)+")"
    espacio = "\n"+"  "*(k+2)
    return "(rama"+espacio+espacio.join(hijos)+")"


def fuente():
    datos = []
    a = tabla(1, 0, datos)
    b = tabla(2, 0, datos)
    texto = f"""import CodexBLasTresRamasDelCertificado

/- Codex B · R605. Certificado de los pasos inversos de densidad al menos 3/7.
Se reproduce con control/CodexBSietePasos.py --lean. -/
namespace CodexBSietePasosPorCadaTresImpares
open CodexBLaPruebaDeUnBloqueInverso (HayBloque)
open CodexBLasTresRamasDelCertificado (Tabla valida todas)
open CodexBLasTresRamasDelCertificado.Tabla (fin rama)
set_option maxHeartbeats 32000000
set_option maxRecDepth 22000

def uno : Tabla :=
  {a}

def dos : Tabla :=
  {b}

theorem primero : valida uno 1 1=true := by decide +kernel

theorem segundo : valida dos 2 1=true := by decide +kernel

theorem inverso {{y : ℕ}} (h : y%3≠0) : HayBloque y :=
  todas uno dos primero segundo h

end CodexBSietePasosPorCadaTresImpares
#print axioms CodexBSietePasosPorCadaTresImpares.primero
#print axioms CodexBSietePasosPorCadaTresImpares.segundo
#print axioms CodexBSietePasosPorCadaTresImpares.inverso
"""
    return texto, datos


def informe():
    texto, datos = fuente()
    if "--lean" in sys.argv:
        print(texto, end="")
        return
    f = Path(__file__).resolve().parents[1]/"cruces"/"CodexBSietePasosPorCadaTresImpares.lean"
    assert f.read_text() == texto
    k = max(a for a, *_ in datos)
    n = sum(3**(k-a) for a, *_ in datos)
    assert n == 2*3**(k-1)
    print("Hojas, secuencias distintas, tritos máximos, unidades cubiertas al expandir",
          len(datos), len({s for _, _, _, s in datos}), k, n)
    print("Números de tritos y de hojas")
    for a, num in sorted(Counter(a for a, *_ in datos).items()):
        print(a, num)
    print("Ejemplos de módulo, resto, origen, pasos, impares y tramos inversos")
    for a, r, x, s in datos[:4]+[max(datos, key=lambda z: sum(z[-1]))]:
        print(3**a, r, x, sum(s), len(s), *s)


if __name__ == "__main__":
    informe()
