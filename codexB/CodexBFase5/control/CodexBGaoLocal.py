"""Importa en memoria la prueba de Gao del repositorio para Lean 4.35.0-rc2.

Se conserva el texto original para el control de huellas. Sólo se ajustan
nombres retirados, cuatro tácticas de Reloj, una de Lagartijas y la impresión
de nombres de axiomas. Las copias compilables se escriben en el temporal.
"""
from pathlib import Path
import re

DEP = Path(__file__).resolve().parents[3] / "depuracion"
GAO = DEP / "gao20260920"
ESPECIALES = {"rachas": DEP / "frente20260910/rachas.lean",
              "cadena_completa": GAO / "cadena_completa.lean"}
CAMBIOS = {
    "Reloj": [
        ("simp only [promedio, ih, paso_reloj]",
         "simp only [promedio, ih]\n                 rfl", 1),
        ("simp [promedio_fuera, RestoGao.interior, racha_cadena]",
         "rw [promedio_fuera _ _ _ (by rfl)]; simp [racha_cadena]", 3)],
    "Lagartijas": [("simpa [paso_hueco,paso_ensayo] using this", "exact this", 1)],
    "Tejonas": [("Finset.filter_card_add_filter_neg_card_eq_card",
                 "Finset.card_filter_add_card_filter_not", 1)]
}
NOMBRES = {"if_neg": "ite_eq_right", "if_pos": "ite_eq_left",
           "if_true": "ite_true", "if_false": "ite_false"}


def gao(importaciones):
    originales, copias = {}, {}

    def agregar(m):
        if m in copias or m.startswith("Mathlib."):
            return
        ruta = ESPECIALES.get(m, GAO / "formal" / (m + ".lean"))
        originales[m] = ruta.read_bytes()
        s = originales[m].decode()
        for otro in importaciones.findall(s):
            agregar(otro)
        for a, b, n in CAMBIOS.get(m, []):
            if s.count(a) != n:
                raise ValueError((m, a))
            s = s.replace(a, b)
        s = re.sub(r"\bif_(?:neg|pos|true|false)\b", lambda t: NOMBRES[t[0]], s)
        s = re.sub(r"(?m)^#print axioms ", "set_option pp.fullNames true in\n#print axioms ", s)
        copias[m] = s.encode()

    agregar("GaoLiteral")
    return originales, copias
