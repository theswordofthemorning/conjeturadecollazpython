/- Sólo una clase de residuos puede tener reunión directa en 15. -/
import VecinaQuince
namespace QuinceDoble
open Salidas TresUnos InduccionVecinas InduccionTresClases HuellaPrefijo
open SincroniaDoble TreceDoble

def Fila (r : Nat) := Iguales 15 r →
    FiltroTres.siempre 15 r=true ∨ FiltroTres.siempre 8 (r%256)=true ∨ r%16384=2133 ∨ FiltroTres.siempre 14 (r%16384)=true ∨ r=1839 ∨ r=30805
instance (r : Nat) : Decidable (Fila r) := by unfold Fila; infer_instance

set_option maxRecDepth 7000 in
set_option maxHeartbeats 7000000 in
theorem tabla :
    (∀ i ∈ List.range 512, Fila (21+64*i) ∧ Fila (63+64*i)) ∧
    (∀ i ∈ List.range 64, Fila (303+512*i)) ∧ ¬Iguales 15 (39768215%32768) := by
  decide +kernel

theorem unica {k H : Nat} (g : 1048576≤k) (t : plazo k≤H)
    (d : Doble k H) : Iguales 15 k → k%32768=30805 := by
  intro e
  have h : 24≤H := by
    unfold plazo altura at t
    have := Nat.le_max_left 20 k.log2
    omega
  obtain ⟨_,v⟩ := sincronia (i:=15) (j:=15) g d (by omega) (by omega)
    (by decide) (by decide) e
  have u := resto e v
  obtain ⟨a,b,c⟩ := tabla
  have n : k≠39768215 := by intro z; subst k; exact c u
  obtain ⟨l,_,m⟩ := filtrar (by omega) n t (fun o => d.1 (incluye (.inl rfl) (.inl o)))
  have y : Fila (k%32768) := by
    unfold TresClasesIzquierda.Tres at l
    rcases l with w|w|w
    · have e := (a (k%32768/64) (List.mem_range.mpr (by omega))).1
      rw [show 21+64*(k%32768/64)=k%32768 by omega] at e
      exact e
    · have e := b (k%32768/512) (List.mem_range.mpr (by omega))
      rw [show 303+512*(k%32768/512)=k%32768 by omega] at e
      exact e
    have e := (a (k%32768/64) (List.mem_range.mpr (by omega))).2
    rw [show 63+64*(k%32768/64)=k%32768 by omega] at e
    exact e
  have z := (FiltroTres.inicial 20 k).mp m
  rcases y u with q|q|q|q|q|q
  · exfalso; exact z 15 (by decide) (by decide) q
  · rw [Nat.mod_mod_of_dvd k (by decide : 256 ∣ 32768)] at q
    exfalso; exact z 8 (by decide) (by decide) q
  · rw [Nat.mod_mod_of_dvd k (by decide : 16384 ∣ 32768)] at q
    exact False.elim (d.2 (VecinaCatorce.apoyo q (by omega)))
  · rw [Nat.mod_mod_of_dvd k (by decide : 16384 ∣ 32768)] at q
    exact False.elim (z 14 (by decide) (by decide) q)
  · exact False.elim (d.2 (VecinaQuince.apoyo q (by omega)))
  exact q

#print axioms tabla
#print axioms unica
end QuinceDoble
