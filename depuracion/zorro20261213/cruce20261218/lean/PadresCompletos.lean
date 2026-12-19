import LeyMinimo

/-! Los 6800 padres son distintos. La masa se descompone según el resto del mínimo
    de la clase, no según el resto del origen que se está muestreando. -/
namespace Raices
open Finset CollatzLocal IgualdadIdentitaria Auditoria QuinceMenos

private def invertir : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,r => 2^k*(r%2) + invertir k (r/2)

private def orden (r : ℕ) := 2^14*(r%36) + invertir 14 (r/36)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem creciente : List.IsChain (· < ·) (pendientes.map orden) := by
  decide +kernel

theorem distintos : pendientes.Nodup :=
  List.Nodup.of_map orden (List.isChain_iff_pairwise.mp creciente).nodup

theorem cuantos : #padres = 6800 := by
  rw [padres,List.toFinset_card_of_nodup distintos,QuinceMenos.cuenta]

theorem en_rango {r : ℕ} (h : r ∈ padres) : 1 < r ∧ r < MF := by
  rw [padres,List.mem_toFinset] at h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp BasesPadres.finito r h)).1

theorem uno : Minimo 1 := ⟨by decide,fun _ hy _ => hy⟩

theorem destino : Ceiling.CommonDensity LlegaA1 (atomo 1) := by
  have he : LlegaA1 = Color (· = 1) := by
    funext x
    apply propext
    rw [llega_a_1_iff]
    exact ⟨fun hx => ⟨1,uno,rfl,hx⟩,by rintro ⟨m,_,rfl,h⟩; exact h⟩
  rw [he]
  exact limite _

noncomputable def carga (r : ℕ) := ley (fun m => m%MF = r)

theorem marca {r : ℕ} (hr : r ∈ padres) :
    Ceiling.CommonDensity (Marca MF r) (carga r) := by
  obtain ⟨h1,h2⟩ := en_rango hr
  have he : Marca MF r = Color (fun m => m%MF = r) := by
    funext x
    apply propext
    constructor
    · rintro ⟨t,hm,e⟩
      exact ⟨Progresion MF r t,(sin_menor (by unfold Progresion; omega)).mpr hm,
        by simp only [Progresion,Nat.mul_add_mod,Nat.mod_eq_of_lt h2],identicos.mpr e⟩
    · rintro ⟨m,hm,hmod,he⟩
      have ht : Progresion MF r (m/MF) = m := by
        rw [Progresion,← hmod,Nat.add_comm,Nat.mod_add_div]
      exact ⟨m/MF,by rw [ht]; exact (sin_menor hm.1).mp hm,by rw [ht]; exact identicos.mp he⟩
  rw [he]
  exact limite _

theorem retira {r : ℕ} (hr : r ∈ padres) : carga r = 0 ↔ Retira MF r := by
  obtain ⟨_,hp,_,_,he⟩ := criterio_padre MF (en_rango hr).1
  rw [determina (marca hr) hp]
  exact he

theorem residuos (S : Finset ℕ) :
    ley (fun m => m%MF ∈ S) = ∑ r ∈ S, carga r := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact nula.mpr fun _ _ => notMem_empty _
  | @insert a S ha ih =>
    rw [sum_insert ha, ← ih, carga, ← sumar]
    · exact misma fun _ _ => mem_insert
    · intro m _ h
      rwa [h]

theorem particion : atomo 1 + ∑ r ∈ padres, carga r = 1 := by
  rw [← residuos, atomo, ← sumar]
  · apply plena
    intro m hm
    rcases eq_or_lt_of_le (show 1 ≤ m from hm.1) with e|h
    · exact .inl e.symm
    · exact .inr (esta (obligado hm h).2)
  · rintro m _ rfl h
    exact (show ¬1 < 1%MF by decide) (en_rango h).1

#print axioms distintos
#print axioms cuantos
#print axioms destino
#print axioms marca
#print axioms retira
#print axioms particion
end Raices
