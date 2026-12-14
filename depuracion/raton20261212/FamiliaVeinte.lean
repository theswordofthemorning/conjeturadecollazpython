/- La familia P(k)=27k+20 del laboratorio basta para los siete saltos. -/
import TablaNueve

namespace Veinte
open Copa Banda SieteRelojes

theorem multiplo : (∀ n, 0<n → Llega n) ↔ Multiplo.Saltos 9 :=
  Multiplo.equivalencia (by decide) Multiplo.Tabla9.descenso

theorem criterio : (∀ n, 0<n → Llega n) ↔ ∀ k, Acierto (P k) := by
  rw [multiplo]
  constructor
  · intro h k
    exact h _ (by unfold P; omega) (by unfold P; omega)
  intro h x _ hx
  have he : P (x/27)=x := by unfold P; omega
  exact he ▸ h (x/27)

theorem imagen (k : Nat) : destino (3*k+2) 1=P k := by
  have := escala (3*k+2) 1
  unfold P
  omega

theorem siguienteP (k : Nat) : destino (P k) 1=P (9*k+6) := by
  have := escala (P k) 1
  unfold P at *
  omega

theorem desplazado : (∀ n, 0<n → Llega n) ↔
    ∀ x : Nat, x%3=2 → Acierto (destino x 1) := by
  rw [criterio]
  constructor
  · intro h x hx
    rw [show destino x 1=P (x/3) by
      rw [←imagen,show 3*(x/3)+2=x by omega]]
    exact h _
  intro h k
  rw [← imagen]
  exact h _ (by omega)

theorem indice (k : Nat) (d : Nat) :
    destino (P k) d=P ((9^d*(4*k+3)-3)/4) := by
  have ha := escala (P k) d
  unfold P at *
  rw [show 4*(27*k+20)+1=27*(4*k+3) by omega, Nat.mul_left_comm] at ha
  omega

theorem fallos {n : Nat} (hn : 0<n) (hf : ¬ Llega n) : ∃ k, ¬Acierto (P k) := by
  apply Classical.byContradiction
  intro h
  apply hf
  exact criterio.mpr (fun k => Classical.byContradiction (fun g => h ⟨k,g⟩)) n hn

#print axioms criterio
#print axioms desplazado
#print axioms indice
#print axioms fallos
end Veinte
