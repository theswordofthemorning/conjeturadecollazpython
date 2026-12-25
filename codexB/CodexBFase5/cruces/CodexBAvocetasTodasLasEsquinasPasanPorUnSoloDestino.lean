import CodexBAvocetasNingunEnlaceNuevoTrasLaMetaComun

/- Codex B · R2098 · Avocetas. Antes del primer descenso se prolonga cada esquina hasta una misma visita. Ningún paso intermedio del socio puede estar bajo el origen. -/
namespace CodexBAvocetasTodasLasEsquinasPasanPorUnSoloDestino
open Salidas (iterar T sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)

def Alto (x J : ℕ) := ∀i≤J,x ≤ iterar i x

def Recta (x J d k y : ℕ) :=
  0<y ∧ y<x ∧ 2*x≤3*y+1 ∧ iterar k y=iterar d x ∧
  iterar (k+(J-d)) y=iterar J x ∧
  ∀i≤k+(J-d),0 < i → x ≤ iterar i y

variable {x J d k y : ℕ}

theorem prolonga (h : Alto x J) (a : d≤J) (p : Esquina x d k)
    (l : y<x) (e : iterar k y=iterar d x) : Recta x J d k y := by
  have f (i : ℕ) (b : i≤k+(J-d)) (r : 0 < i) : x ≤ iterar i y := by
    by_cases m : i<k
    · by_contra! c
      have z : Cita x d (k-i) :=
        ⟨_,c,by rw [← sumar,Nat.add_sub_of_le m.le,e]⟩
      have := (p.2 d le_rfl (k-i) (by omega) z).2
      omega
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt m)
    rw [sumar,e,← sumar]
    exact h _ (by omega)
  have g : 0<k := by
    by_contra! b
    rw [show k=0 by omega] at e
    change y=iterar d x at e
    exact l.not_ge (e.symm ▸ h d a)
  have u := f 1 (by omega) (by decide)
  change x≤T y at u
  have v : 0<y ∧ 2*x≤3*y+1 := by
    unfold T at u
    split at u <;> omega
  exact ⟨v.1,l,v.2,e,by rw [sumar,e,← sumar,Nat.add_sub_of_le a],f⟩

end CodexBAvocetasTodasLasEsquinasPasanPorUnSoloDestino
#print axioms CodexBAvocetasTodasLasEsquinasPasanPorUnSoloDestino.prolonga
