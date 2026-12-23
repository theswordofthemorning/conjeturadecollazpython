"""R78. Mayores preimágenes de los 18 representantes ternarios.
Verifica contra todos los orígenes de W en la fecha exacta 44.
"""
import argparse
from pathlib import Path
import runpy

A = runpy.run_path(str(Path(__file__).with_name("CodexBClasesCriticas.py")))
BASE, FINALES, M, W, T, traza, entradas, clases = (A[k] for k in
    ("BASE", "FINALES", "M", "W", "T", "traza", "entradas", "leidas"))
LISTA = clases()


def datos():
    for r, t, d, g, h in FINALES:
        w = r+M*t
        xs = sorted(y for _, y in entradas(g, 44, 44))
        assert xs[-1] == w and len(xs) == len(set(xs))
        for y in xs:
            z, p = traza(y, 44)
            assert y % M in W and z == g and 2+p >= h
        yield g, h, w, xs


def lean(filas):
    cab = """import CodexBMaximoEnBase

/- Codex B · Generado por control/CodexBMaximos.py --lean.
   Los orígenes de cada representante se vuelven a verificar en Lean. -/
namespace CodexBDieciochoMaximos
open CodexBMaximoEnBase
open CodexBTarjetas45 (finales)
set_option maxRecDepth 50000
set_option maxHeartbeats 400000000
set_option Elab.async false
"""
    ls = []
    for i, (g, h, w, xs) in enumerate(filas):
        lista = ",".join(map(str, xs))
        ls.append(f"def c{i} : Base := ⟨{g},{h},{w},\n  [{lista}]⟩")
    cab += "\n" + "\n".join(ls)
    nombres = ",".join(f"c{i}" for i in range(len(filas)))
    cab += f"\n\ndef bases := [{nombres}]\n"
    cab += "\ntheorem estan : enlaza bases=true := by decide +kernel\n\n"
    cab += "\n".join(f"private theorem b{i} : valida c{i}=true := by decide +kernel"
                     for i in range(len(filas)))
    pruebas = ",".join(f"b{i}" for i in range(len(filas)))
    cab += f"""

theorem todas : bases.all valida=true := by
  simp only [bases,List.all_cons,List.all_nil,Bool.true_and,{pruebas}]

end CodexBDieciochoMaximos
#print axioms CodexBDieciochoMaximos.estan
#print axioms CodexBDieciochoMaximos.todas
"""
    return cab


def critico(z):
    return z % M not in W and any(z % 3**h == a for a, h in LISTA)


def mayor(z):
    if not critico(z):
        return None
    for r, t, d, g, h in FINALES:
        n, a = divmod(z, 3**h)
        if a == g:
            w = r+M*(t+2**d*n)
            assert traza(w, 44)[0] == z
            return w
    raise AssertionError(z)


def consulta(z):
    if z <= 0 or (not z % 3 and z % M not in W):
        raise ValueError("Se requiere un positivo no múltiplo de tres o un viajero de W")
    w = mayor(z)
    if w is None:
        i, w = next(entradas(z, 0, 43))
    else:
        i = 44
    print(f"P_{w%M}({w//M}) = {w}")
    print(f"fecha {i}   {z}")
    print(f"fecha {i+1}   {T(z)}")
    return i, w


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", action="store_true", help="emite el certificado para Lean")
    p.add_argument("--punto", type=int, help="selecciona el relevo de un destino")
    a = p.parse_args()
    if a.punto is not None:
        if a.punto <= 0 or (not a.punto % 3 and a.punto % M not in W):
            p.error("Se requiere un positivo no múltiplo de tres o un viajero de W")
        consulta(a.punto)
        return
    filas = list(datos())
    if a.lean:
        print(lean(filas), end="")
        return
    assert lean(filas) == (BASE / "cruces/CodexBDieciochoMaximos.lean").read_text()
    print("g   h   máximo   orígenes")
    for g, h, w, xs in filas:
        print(g, h, w, len(xs), sep="   ")
    print("Orígenes de los 18 representantes", sum(len(xs) for _, _, _, xs in filas))
    for z in (1, 27, 513801205, 604228462, 87377889166):
        i, w = consulta(z)
        todos = list(entradas(z, 0, 44))
        assert i == todos[0][0]
        if i == 44:
            assert w == max(y for _, y in todos)


if __name__ == "__main__":
    main()
