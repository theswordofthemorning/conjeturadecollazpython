import CosteFlexible
import Diccionario

/-!
  Ratón y Leonas. Un vértice guarda la precisión ternaria adicional, el
  tiempo, el déficit, el ancho de bloque y los índices de sus premisas.
  La tabla puede ser cualquier función. Sólo se acepta tras comprobar
  cada paso y que todas las dependencias sean estrictamente anteriores.
-/
namespace Ratón.Flexible
open CollatzLocal.Narrow

def extra (v : ℕ) := parte v 0 14
def tiempo (v : ℕ) := parte v 14 19
def credito (v : ℕ) := parte v 33 28
def ancho (v : ℕ) := parte v 61 9
def previo (v : ℕ) := parte v 70 16
def opcion (v : ℕ) := parte v 86 16
def bloques (v : ℕ) := parte v 102 7

def valida (dic : ℕ) (tabla : ℕ → ℕ) (i : ℕ) : Bool :=
  let v := tabla i
  if i = 0 then
    decide (extra v = 2402 ∧ tiempo v = 313028 ∧ credito v = 26083328)
  else
    let D := ancho v
    let s := num dic D
    let t := dif dic D
    let p := tabla (previo v)
    let m := bloques v
    decide (previo v < i ∧ 183 ≤ D ∧ D ≤ 500 ∧ 0 < s) &&
      if opcion v = 0 then
        decide (extra v = extra p + 13*(m+1) ∧
          Cabe (extra p) (tiempo p) (tiempo v) D m s ∧
          Ultima D s t (credito p) (credito v))
      else
        let u := tabla (opcion v - 1)
        decide (opcion v - 1 < i ∧ extra u = extra p + 13*(m+1) ∧
          extra v = extra p + 13*(m+1) + 13 ∧
          tiempo u + 278 ≤ tiempo v ∧ Cabe (extra p) (tiempo p) (tiempo v - 123) D m s ∧
          Bifurca D s t (credito p) (credito u) (credito v))

theorem cadena {F : Finset ℕ} {dic n : ℕ} {tabla : ℕ → ℕ}
    (base : Deficit F 2400 2402 313028 26083328)
    (ganancias : Cubos dic) (h : Tramo (valida dic tabla) 0 n)
    (i : ℕ) (hi : i < n) :
    Deficit F 2400 (extra (tabla i)) (tiempo (tabla i)) (credito (tabla i)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have he := h i (by omega) (by omega)
    dsimp only [valida] at he
    split at he
    · obtain ⟨hr,ht,hx⟩ := of_decide_eq_true he
      rwa [hr,ht,hx]
    rw [Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨hp,hd,hu,hs⟩,hz⟩ := he
    have anterior := ih _ hp (lt_trans hp hi)
    have hg : CubeGain (ancho (tabla i)-91) 8 (num dic (ancho (tabla i)))
        (dif dic (ancho (tabla i))) := ganancias _ hd hu hs
    split at hz
    · obtain ⟨hr,hc,hf⟩ := of_decide_eq_true hz
      rw [hr]
      exact cerrar anterior hg hc hf
    obtain ⟨hq,hl,hr,ht,hc,hf⟩ := of_decide_eq_true hz
    have otro := ih _ hq (lt_trans hq hi)
    rw [hl] at otro
    rw [hr]
    exact unir anterior otro hg hc ht hf

#print axioms cadena
end Ratón.Flexible
