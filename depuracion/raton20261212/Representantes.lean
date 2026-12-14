/- Representantes permanentes de las clases y descenso sin sincronizar relojes. -/
import ClasesFinitas
import DesfaseMarca

namespace Extensiones
open Salidas TresUnos Copa PruebaM

def Principal (b : ℕ) := ∀ i, 0 < i → i<b → ¬Comparten i b

theorem unir {a b c : ℕ} (ha : Comparten a b) (hb : Comparten b c) : Comparten a c := by
  obtain ⟨j,hj⟩ := ha
  obtain ⟨k,hk⟩ := hb
  exact ⟨j+k,(conservar (Nat.le_add_right j k) hj).trans (conservar (Nat.le_add_left k j) hk)⟩

theorem representante {b : ℕ} (hb : 0<b) :
    ∃ i, 0 < i ∧ i ≤ b ∧ Principal i ∧ Comparten i b := by
  classical
  have he : ∃ i, 0 < i ∧ Comparten i b := ⟨b,hb,0,rfl⟩
  obtain ⟨hi,hc⟩ := Nat.find_spec he
  refine ⟨Nat.find he,hi,Nat.find_min' he ⟨hb,0,rfl⟩,?_,hc⟩
  intro j hj hl hh
  exact Nat.find_min he hl ⟨hj,unir hh hc⟩

theorem fin_union (n : ℕ) :
    ∃ B, ∀ i b, i≤n → B<b → ¬Comparten i b := by
  induction n with
  | zero =>
    obtain ⟨k,hk⟩ := clase_finita 0
    refine ⟨k,?_⟩
    intro i b hi hb he
    rw [show i=0 by omega] at he
    have := ((hk b (by omega)).mp he).1
    omega
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨k,hk⟩ := clase_finita (n+1)
    refine ⟨B+n+1+k,?_⟩
    intro i b hi hb he
    by_cases hl : i≤n
    · exact hB i b hl (by omega) he
    rw [show i=n+1 by omega] at he
    have := ((hk b (by omega)).mp he).1
    omega

theorem infinitos (n : ℕ) : ∃ b, n<b ∧ Principal b := by
  obtain ⟨B,hB⟩ := fin_union n
  obtain ⟨i,_,_,hi,he⟩ := representante (show 0<B+1 by omega)
  exact ⟨i,lt_of_not_ge (fun h => hB i (B+1) h (by omega) he),hi⟩

theorem principal_acotado {b d : ℕ} (hb : 0<b) (hd : Defecto b d) :
    Principal b ↔ Inicial (fecha d) b := by
  constructor
  · exact fun h i hi hl he => h i hi hl ⟨_,he⟩
  intro h i hi hl he
  obtain ⟨t,ht⟩ := he
  have hm := ((sin_espera hb hi hd).mp ⟨t,ht.symm⟩).2
  exact h i hi hl hm.symm

theorem descenso_principal : Mersenne ↔ ∀ b, 1<b → Principal b →
    ∃ i, 0 < i ∧ i<b ∧ Principal i ∧ Junta (U i) (U b) := by
  rw [todos]
  constructor
  · intro h b hb _
    obtain ⟨t,ht⟩ := h b (by omega)
    exact ⟨1,by decide,hb,by intro j hj hl; omega,0,t,by rw [ht]; decide⟩
  intro h b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb
    by_cases h1 : b=1
    · exact ⟨0,by rw [h1]; decide⟩
    by_cases hp : Principal b
    · obtain ⟨i,hi,hl,_,hh⟩ := h b (by omega) hp
      exact (mismo_fin hh).mp (ih i hl hi)
    obtain ⟨i,hi,hl,hp',t,ht⟩ := representante hb
    have hj : Junta (U i) (U b) := ⟨t,t,congrArg Prod.fst ht⟩
    have hu : i≠b := by rintro rfl; exact hp hp'
    exact (mismo_fin hj).mp (ih i (by omega) hi)

def ConDiferencia (i b : ℕ) (z : ℤ) :=
  ∃ t u, Dentro i t ∧ Dentro b u ∧ iterar t (U i)=iterar u (U b) ∧ (u:ℤ)-t=z

theorem fin_desfase {i : ℕ} (hi : 0 < i) (z : ℤ) :
    ∃ B, ∀ b, 0<b → ConDiferencia i b z → b≤B := by
  by_cases h : ∃ c, 0<c ∧ ConDiferencia i c z
  · obtain ⟨c,hc,w,v,hw,hv,hf,hd⟩ := h
    obtain ⟨k,hk⟩ := clase_finita c
    refine ⟨c+k,?_⟩
    rintro b hb ⟨t,u,ht,hu,he,hh⟩
    obtain ⟨m,hm⟩ := desfase_unico hi hb hc ht hu hw hv he hf (by omega)
    have := ((hk b hb).mp ⟨m,hm.symm⟩).1
    omega
  exact ⟨0,fun b hb he => False.elim (h ⟨b,hb,he⟩)⟩

theorem fin_acotado {i : ℕ} (hi : 0 < i) (d : ℕ) :
    ∃ B, ∀ b z, 0<b → ConDiferencia i b z → -(d:ℤ)≤z → z≤d → b≤B := by
  induction d with
  | zero =>
    obtain ⟨B,hB⟩ := fin_desfase hi 0
    refine ⟨B,?_⟩
    intro b z hb he hl hr
    exact hB b hb (by rwa [show z=0 by omega] at he)
  | succ d ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := fin_desfase hi (d+1)
    obtain ⟨E,hE⟩ := fin_desfase hi (-(d+1))
    refine ⟨B+C+E,?_⟩
    intro b z hb he hl hr
    by_cases hu : z=(d:ℤ)+1
    · rw [hu] at he
      have := hC b hb he
      omega
    by_cases hm : z=-((d:ℤ)+1)
    · rw [hm] at he
      have := hE b hb he
      omega
    have := hB b z hb he (by omega) (by omega)
    omega

end Extensiones

#print axioms Extensiones.representante
#print axioms Extensiones.infinitos
#print axioms Extensiones.principal_acotado
#print axioms Extensiones.descenso_principal
#print axioms Extensiones.fin_desfase
#print axioms Extensiones.fin_acotado
