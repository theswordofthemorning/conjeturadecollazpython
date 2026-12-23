import CodexBNuevesCota
import PadresCompletos

/- Codex B · La propiedad matemática de las casillas de la fase 4.
   Se cuentan juntas las columnas en que queda al menos un padre.
   El algoritmo de acreditación puede detectar sólo una parte. -/
namespace CodexBPadresNueves
open Salidas Reinicios Finset IgualdadIdentitaria QuinceMenos Raices
open CodexBNuevesCota
variable {D s n N u k h : ℕ}

def Menor (x : ℕ) := ∃ y, 0<y ∧ y<x ∧ Identicos x y

def Cierra (D s : ℕ) := ∀ r∈padres, ∀ j, Menor (r+MF*(s+D*j))

noncomputable def faltan (D : ℕ) := by
  classical
  exact (range D).filter fun s=>¬Cierra D s

theorem miembro : s∈faltan D ↔ s<D ∧ ¬Cierra D s := by
  classical
  simp only [faltan,mem_filter,mem_range]

theorem acredita (g : Gana 589824 100000 n D s) : Cierra D s := by
  intro r a j
  obtain ⟨l,t⟩ := en_rango a
  let x := r+MF*(s+D*j)
  have f : 100000*iterar n x<x := g r t j
  exact ⟨_,BasesPadres.positivo n x (by unfold x;omega),by omega,adelante n x⟩

theorem permanente (g : ¬Collatz) :
    ∃ r∈padres, ∃ t, ¬Menor (r+MF*t) ∧ ∀ D, 0<D → t%D∈faltan D := by
  rw [reduccion] at g
  push Not at g
  obtain ⟨x,_,v,f⟩ := g
  have a : ¬Menor x := by
    rintro ⟨y,l,p,e⟩
    exact f y l p e
  refine ⟨x%MF,esta v,x/MF,by rwa [Nat.mod_add_div],fun D p=>miembro.mpr
    ⟨Nat.mod_lt _ p,fun u=>?_⟩⟩
  have z := u _ (esta v) (x/MF/D)
  rw [Nat.mod_add_div,Nat.mod_add_div] at z
  exact a z

theorem completo (p : 0<D) : faltan D=∅ ↔ Collatz := by
  constructor
  · intro l
    by_contra g
    obtain ⟨_,_,_,_,f⟩ := permanente g
    have a := f D p
    rw [l] at a
    exact notMem_empty _ a
  intro g
  apply eq_empty_of_forall_notMem
  intro s a
  refine (miembro.mp a).2 (fun r t j=>ley_iff_collatz.mpr g _ ?_)
  have := (en_rango t).1
  omega

theorem limite (p : 0<u) (l : 24*(N+6)≤n) :
    10^N*#(faltan (32^n*u))<32^n*u := by
  obtain ⟨A,t,g⟩ := simultaneas p l
  have f : faltan (32^n*u)⊆A := by
    intro s a
    obtain ⟨v,h⟩ := miembro.mp a
    by_contra q
    exact h (acredita (g _ v q))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card f)) t

theorem tantos (h : ℕ) (l : 120*(N+6)≤k) :
    10^N*#(faltan (2^k*3^h))<2^k*3^h := by
  let n := 24*(N+6)
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le (show 5*n≤k by unfold n;omega)
  rw [e,pow_add,pow_mul,mul_assoc]
  exact limite (by positivity : 0<2^a*3^h) (show 24*(N+6)≤n from le_rfl)

theorem ambos (g : ¬Collatz) (h : ℕ) (l : 120*(N+6)≤k) :
    0<#(faltan (2^k*3^h)) ∧ 10^N*#(faltan (2^k*3^h))<2^k*3^h := by
  obtain ⟨_,_,_,_,f⟩ := permanente g
  exact ⟨card_pos.mpr ⟨_,f _ (by positivity)⟩,tantos h l⟩

theorem fijo (p : 0<D) (q : D≤10^N) :
    10^N*#(faltan D)<D ↔ Collatz := by
  rw [←completo p]
  constructor
  · intro h
    by_contra l
    have c := card_pos.mpr (nonempty_iff_ne_empty.mpr l)
    have := Nat.le_mul_of_pos_right (10^N) c
    omega
  intro g
  rw [g,card_empty,mul_zero]
  exact p

theorem diciembre :
    10^119*#(faltan (2^373*3^14))<2^373*3^14 ↔ Collatz :=
  fijo (by positivity) (by decide +kernel)

end CodexBPadresNueves

#print axioms CodexBPadresNueves.permanente
#print axioms CodexBPadresNueves.completo
#print axioms CodexBPadresNueves.tantos
#print axioms CodexBPadresNueves.ambos
#print axioms CodexBPadresNueves.diciembre

