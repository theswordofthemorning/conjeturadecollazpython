/- El coste en tamaño sin imponer plazos. Sólo T y enteros positivos. -/
import LimitesTres
namespace TresUnos
open Salidas Copa

theorem trans {x y z : Nat} (h : Junta x y) (g : Junta y z) : Junta x z := by
  obtain ⟨i,j,e⟩ := h
  obtain ⟨k,l,f⟩ := g
  exact ⟨i+k,l+j,by rw [sumar i, sumar l, e, ← f, ← sumar, Nat.add_comm j, sumar]⟩

theorem externo (x : Nat) (hx : 0 < x) :
    ∃ m, m%8 = 7 ∧ m ≤ max 7 (2*x+1) ∧ Junta x m := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x ≤ 2
    · rcases (show x = 1 ∨ x = 2 by omega) with h|h
      · subst x
        exact ⟨7,by decide,by decide,1,10,by decide⟩
      · subst x
        exact ⟨7,by decide,by decide,0,10,by decide⟩
    by_cases hb : x%8 = 7
    · exact ⟨x,hb,by omega,0,0,rfl⟩
    by_cases ho : x%16 = 11
    · exact ⟨2*x+1,(once x ho).1,by omega,4,5,(once x ho).2⟩
    have descenso : ∃ i, 0 < iterar i x ∧ iterar i x < x := by
      by_cases hp : x%2 = 0
      · exact ⟨1,by unfold iterar; simp only [iterar, T, hp, if_true]; omega⟩
      by_cases hu : x%4 = 1
      · refine ⟨2,?_⟩
        rw [iterar, paso ((3*x+1)/2) (by omega), iterar,
            paso ((3*x+1)/4) (by omega), iterar]
        omega
      · have ht : x%16 = 3 := by omega
        refine ⟨4,?_⟩
        rw [iterar, paso ((3*x+1)/2) (by omega), iterar, paso ((9*x+5)/4) (by omega),
            iterar, paso ((9*x+5)/8) (by omega), iterar, paso ((9*x+5)/16) (by omega), iterar]
        omega
    obtain ⟨i, hp, hl⟩ := descenso
    obtain ⟨m, hm, hc, j, k, he⟩ := ih _ hl hp
    exact ⟨m,hm,by omega,i+j,k,by rw [sumar,he]⟩

def Reduccion : Prop :=
  ∀ n, n%8 = 7 → 7 < n → ∃ m, m%8 = 7 ∧ m < n ∧ Junta n m

theorem criterio : (∀ n, 0 < n → Llega n) ↔ Reduccion := by
  constructor
  · intro h n _ hn
    obtain ⟨i,hi⟩ := h n (by omega)
    exact ⟨7,by decide,hn,i,11,by rw [hi]; decide⟩
  · intro h
    have base : ∀ m, m%8 = 7 → Llega m := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        by_cases h7 : m = 7
        · exact ⟨11,by rw [h7]; decide⟩
        obtain ⟨z,hz,hl,hj⟩ := h m hm (by omega)
        exact (mismo_fin hj).mpr (ih z hl hz)
    intro n hn
    obtain ⟨m,hm,_,hj⟩ := externo n hn
    exact (mismo_fin hj).mpr (base m hm)

theorem margen (n x : Nat) (hn : n > 7) (hx : 0 < x) (h : 2*x+1 < n)
    (hj : Junta n x) : ∃ m, m%8 = 7 ∧ m < n ∧ Junta n m := by
  obtain ⟨m,hm,hc,he⟩ := externo x hx
  exact ⟨m,hm,by omega,trans hj he⟩

end TresUnos
#print axioms TresUnos.externo
#print axioms TresUnos.criterio
#print axioms TresUnos.margen

namespace TresUnos
open Salidas Copa

theorem una_entrada (k : Nat) :
    (16*k+15)%8 = 7 ∧ 16*k+15 < 24*k+23 ∧ T (16*k+15) = 24*k+23 := by
  unfold T
  split <;> omega

/-- Sustitución de los tres unos que terminan en 10111 por su socio menor. -/
def Mixta (n : Nat) : Prop :=
  (n%8 = 7 ∧ n%32 ≠ 23) ∨ n%16 = 11

theorem cambio (n : Nat) (hn : n%8 = 7) :
    ∃ x, Mixta x ∧ x ≤ n ∧ Junta n x := by
  by_cases h : n%32 = 23
  · have he : n = 32*(n/32)+23 := by omega
    have hp := enlace (n/32)
    exact ⟨16*(n/32)+11, Or.inr (by omega), by omega, 5, 4, by
      conv => lhs; rw [he, hp.2.1]
      rw [hp.1]⟩
  · exact ⟨n,Or.inl ⟨hn,h⟩,Nat.le_refl _,0,0,rfl⟩

theorem sacar_dos (x : Nat) (h : Mixta x) (hr : x%3 = 2) :
    ∃ z, Mixta z ∧ z < x ∧ Junta x z := by
  have he : x = 3*(x/3)+2 := by omega
  have ha : (2*(x/3)+1)%8 = 7 := by unfold Mixta at h; omega
  obtain ⟨z,hz,hl,hj⟩ := cambio _ ha
  exact ⟨z,hz,by omega,trans (y := 2*(x/3)+1) ⟨0,1,by
    rw [iterar, iterar, iterar, paso x (by omega)]⟩ hj⟩

def Base (n : Nat) : Prop := Mixta n ∧ n%3 ≠ 2

theorem sin_aumento (x : Nat) (hx : x ≥ 7) :
    ∃ m, Base m ∧ m ≤ x ∧ Junta x m := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hb : Base x
    · exact ⟨x,hb,by omega,0,0,rfl⟩
    have menor : ∃ z, 0 < z ∧ z < x ∧ Junta x z := by
      by_cases hm : Mixta x
      · obtain ⟨z,hz,hl,he⟩ := sacar_dos x hm (by exact Classical.byContradiction (fun h => hb ⟨hm,h⟩))
        exact ⟨z,by unfold Mixta at hz; omega,hl,he⟩
      by_cases ht : x%8 = 7
      · obtain ⟨z,hz,hl,he⟩ := cambio x ht
        have hn : z ≠ x := by rintro rfl; contradiction
        exact ⟨z,by unfold Mixta at hz; omega,by omega,he⟩
      by_cases hp : x%2 = 0
      · exact ⟨x/2,by omega,by omega,1,0,by rw [iterar,iterar,iterar,paso (x/2) (by omega)]⟩
      by_cases hu : x%4 = 1
      · refine ⟨(3*x+1)/4,by omega,by omega,2,0,?_⟩
        rw [iterar, iterar, paso ((3*x+1)/2) (by omega), iterar, paso ((3*x+1)/4) (by omega), iterar]
      · have hh : x%16 = 3 := by unfold Mixta at hm; omega
        refine ⟨(9*x+5)/16,by omega,by omega,4,0,?_⟩
        rw [iterar, iterar, paso ((3*x+1)/2) (by omega), iterar, paso ((9*x+5)/4) (by omega),
            iterar, paso ((9*x+5)/8) (by omega), iterar, paso ((9*x+5)/16) (by omega), iterar]
    obtain ⟨z,hz,hl,he⟩ := menor
    by_cases h7 : 7 ≤ z
    · obtain ⟨m,hm,hc,hj⟩ := ih z hl h7
      exact ⟨m,hm,by omega,trans he hj⟩
    have hh : Llega z := by
      rcases (show z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 by omega) with h|h|h|h|h|h
      · exact ⟨0,by rw [h]; decide⟩
      · exact ⟨1,by rw [h]; decide⟩
      · exact ⟨5,by rw [h]; decide⟩
      · exact ⟨2,by rw [h]; decide⟩
      · exact ⟨4,by rw [h]; decide⟩
      · exact ⟨6,by rw [h]; decide⟩
    obtain ⟨k,hk⟩ := hh
    exact ⟨7,by unfold Base Mixta; decide,hx,trans he ⟨k,11,by rw [hk]; decide⟩⟩

end TresUnos
#print axioms TresUnos.una_entrada
#print axioms TresUnos.sin_aumento
