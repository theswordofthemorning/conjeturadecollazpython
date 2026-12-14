/- Los tres pesos de la reducción de Rozier. Aquí se cuantifica sobre el origen. -/
import RealizarCamaleonas

namespace Camaleonas
open CambiosFantasma Salidas TresUnos
open PuenteFases (referencia)

def Banda (g l q : Nat) : Prop :=
  if g=1 then q=l else if g≤10 then 2*l≤3*q+2 ∧ 3*q≤2*l+2 else 11*q≤7*l+21

instance (g l q : Nat) : Decidable (Banda g l q) := by unfold Banda; infer_instance

set_option maxHeartbeats 1000000 in
theorem tabla_banda : ∀ g ∈ fases,
    (if g=1 then PuenteFases.peso (periodo g) g=periodo g
     else if g≤10 then 3*PuenteFases.peso (periodo g) g=2*periodo g
     else 11*PuenteFases.peso (periodo g) g=7*periodo g) ∧
    ∀ l : Fin (periodo g), Banda g l.val (PuenteFases.peso l.val g) := by
  decide +kernel

theorem banda {g : Nat} (hg : g ∈ fases) (l : Nat) : Banda g l (PuenteFases.peso l g) := by
  obtain ⟨hp,hr,_⟩ := tabla g hg
  obtain ⟨hd,hb⟩ := tabla_banda g hg
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases h : l<periodo g
    · exact hb ⟨l,h⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    subst l
    have hi := ih k (by omega)
    rw [vuelta,hr]
    unfold Banda at hi ⊢
    split at hd <;> split at hi <;> split <;> try omega
    all_goals split at hd <;> split at hi <;> split <;> omega

def Posible (m q e : Nat) :=
  ∃ x cs, 0<x ∧ x%3≠0 ∧ Valida cs ∧ cs.length≤m ∧ pasos cs=q+e ∧
    peso (q+e) x=q ∧ Imitacion x cs

theorem varios {m q e k : Nat} (hk : 0<k)
    (hs : (q=412*k ∧ e=242*k) ∨ (q=378*k ∧ e=191*k) ∨ (q=330*k ∧ e=119*k))
    (h : Posible m q e) : 2≤m := by
  obtain ⟨x,cs,_,_,hv,hl,hj,hq,hi⟩ := h
  have hc := peso_total hi
  rw [hj,hq] at hc
  cases cs with
  | nil => rw [pasos] at hj; omega
  | cons c cs =>
    cases cs with
    | cons d cs => simp only [List.length_cons] at hl; omega
    | nil =>
      have hp := por_lista hv
      rw [hj,←hc] at hp
      simp only [List.length_cons,List.length_nil] at hp
      unfold extra at hp
      have hg := (hv c (by simp)).2
      have hb := banda hg c.l
      simp only [pasos,cuenta,Nat.add_zero] at hj hc
      rw [←hc,hj] at hb
      unfold Banda at hb
      split at hb
      · omega
      · split at hb <;> omega

theorem primero {k m : Nat} (hk : 0<k) :
    Posible m (412*k) (242*k) ↔ (242*k-extra (412*k)+2)/3 ≤ m := by
  constructor
  · intro h
    have hm := varios hk (Or.inl ⟨rfl,rfl⟩) h
    have := (exacta hm).mp h
    omega
  · intro h
    have hm : 2≤m := by unfold extra at h; omega
    exact (exacta hm).mpr (by omega)

theorem segundo {k m : Nat} (hk : 0<k) :
    Posible m (378*k) (191*k) ↔ 2≤m := by
  refine ⟨varios hk (Or.inr (Or.inl ⟨rfl,rfl⟩)),fun hm => (exacta hm).mpr ?_⟩
  unfold extra
  omega

theorem tercero {k m : Nat} (hk : 0<k) :
    Posible m (330*k) (119*k) ↔ 2≤m := by
  refine ⟨varios hk (Or.inr (Or.inr ⟨rfl,rfl⟩)),fun hm => (exacta hm).mpr ?_⟩
  unfold extra
  omega

theorem exactitud {a m : Nat} (ha : 0<a) :
    Posible m (412*(21*a)) (242*(21*a)) ↔ 46*a≤m := by
  rw [primero (by omega)]
  unfold extra
  omega

#print axioms tabla_banda
#print axioms primero
#print axioms segundo
#print axioms tercero
#print axioms exactitud
end Camaleonas
