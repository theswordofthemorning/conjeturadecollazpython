/- Tritonas y Leonas. Par del vecino derecho, con los relojes del atajo.
   La reducción se refiere a la pregunta por un par, no al origen de Ratón. -/
import QuinceMenos

namespace Intercambios
open IgualdadIdentitaria Salidas QuinceMenos

def P (x : Nat) := Identicos x (3*x+2)

theorem mover (x y h : Nat) :
    Identicos x y ↔ Identicos (iterar h x) (iterar h y) := by
  have iz := adelante h x
  have de := adelante h y
  exact ⟨fun a => identicos_trans (identicos_symm iz) (identicos_trans a de),
         fun a => identicos_trans iz (identicos_trans a (identicos_symm de))⟩

theorem intercambia {x y h : Nat} (a : iterar h x = 3*y+2)
    (b : iterar h (3*x+2) = y) : P x ↔ P y := by
  unfold P
  rw [mover x _ h, a, b]
  exact ⟨identicos_symm, identicos_symm⟩

theorem seis (t : Nat) : P (56+64*t) ↔ P (8+9*t) := by
  apply intercambia (h:=6)
  · have h := afin (k:=6) (r:=56) (s:=3) (x:=26) (by decide +kernel) 1 t
    change iterar 6 (56+64*t)=26+27*t at h
    omega
  · have h := afin (k:=6) (r:=170) (s:=1) (x:=8) (by decide +kernel) 3 t
    change iterar 6 (170+192*t)=8+9*t at h
    rwa [show 3*(56+64*t)+2=170+192*t by omega]

theorem siete (t : Nat) : P (108+128*t) ↔ P (23+27*t) := by
  apply intercambia (h:=7)
  · have h := afin (k:=7) (r:=108) (s:=4) (x:=71) (by decide +kernel) 1 t
    change iterar 7 (108+128*t)=71+81*t at h
    omega
  · have h := afin (k:=7) (r:=326) (s:=2) (x:=23) (by decide +kernel) 3 t
    change iterar 7 (326+384*t)=23+27*t at h
    rwa [show 3*(108+128*t)+2=326+384*t by omega]

theorem par_siguiente {x : Nat} (hx : 0<x) :
    ∃ s q v : Nat, x+1 = 2^s*q ∧ q%2=1 ∧ v+1=3^s*q ∧
      0<v ∧ v%2=0 ∧ (P x ↔ P v) := by
  obtain ⟨s,q,e,hq⟩ := Cimas.quita (show 0<x+1 by omega)
  have a := repetir vuelta1 s x q e
  have b := repetir vuelta1 s (3*x+2) (3*q) (by rw [Nat.mul_left_comm,←e]; omega)
  rw [Nat.one_mul] at a b
  rw [Nat.mul_left_comm] at b
  have impar : (3^s*q)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod,hq]
    simp
  have pos : 0 < iterar s x := by
    by_cases hs : s=0
    · simpa [hs,iterar] using hx
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
    rw [Nat.pow_succ',Nat.mul_assoc] at a
    omega
  refine ⟨s,q,iterar s x,e,hq,a,pos,by omega,?_⟩
  unfold P
  rw [mover x _ s,show iterar s (3*x+2)=3*iterar s x+2 by omega]

theorem fusion {x : Nat} (hx : x%4=2) : P x := by
  exact encuentro (i:=2) (j:=2) (Cimas.juntas x (3*x+2) (x+1) rfl (by omega) (by omega))

theorem limite_seis {s t q v : Nat} (a : 8+9*t+1=2^s*q) (b : v+1=3^s*q) :
    v < 56+64*t ↔ s<5 := by
  constructor
  · intro hv
    apply Nat.lt_of_not_ge
    intro j
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le j
    rw [Nat.pow_add,Nat.mul_assoc] at a b
    have le := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by decide : 2≤3) k)
    simp only [Nat.reducePow] at a b
    omega
  intro j
  have : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [Nat.reducePow] at a b <;> omega

theorem limite_siete {s t q v : Nat} (a : 23+27*t+1=2^s*q) (b : v+1=3^s*q) :
    v < 108+128*t ↔ s<4 := by
  constructor
  · intro hv
    apply Nat.lt_of_not_ge
    intro j
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le j
    rw [Nat.pow_add,Nat.mul_assoc] at a b
    have le := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by decide : 2≤3) k)
    simp only [Nat.reducePow] at a b
    omega
  intro j
  have : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> simp only [Nat.reducePow] at a b <;> omega

def queda (x : Nat) : Prop :=
  (x%64=56 → x%2048=2040) ∧ (x%128=108 → x%2048=1132)

theorem acorta {x : Nat} (h : ¬queda x) :
    ∃ v, 0<v ∧ v<x ∧ v%2=0 ∧ (P x ↔ P v) := by
  have casos : (x%64=56 ∧ x%2048≠2040) ∨ (x%128=108 ∧ x%2048≠1132) := by
    unfold queda at h
    omega
  rcases casos with h|h
  · let t := x/64
    have e : x=56+64*t := by unfold t; omega
    obtain ⟨s,q,v,a,_,b,ho,hp,he⟩ := par_siguiente (show 0<8+9*t by omega)
    have hs : s<5 := by
      apply Nat.lt_of_not_ge; intro j
      have dv : 32 ∣ 8+9*t+1 := by rw [a]; exact Nat.dvd_trans (Nat.pow_dvd_pow 2 j) (Nat.dvd_mul_right _ _)
      omega
    refine ⟨v,ho,?_,hp,(show P x ↔ P (8+9*t) by rw [e]; exact seis t).trans he⟩
    exact e.symm ▸ (limite_seis a b).mpr hs
  · let t := x/128
    have e : x=108+128*t := by unfold t; omega
    obtain ⟨s,q,v,a,_,b,ho,hp,he⟩ := par_siguiente (show 0<23+27*t by omega)
    have hs : s<4 := by
      apply Nat.lt_of_not_ge; intro j
      have dv : 16 ∣ 23+27*t+1 := by rw [a]; exact Nat.dvd_trans (Nat.pow_dvd_pow 2 j) (Nat.dvd_mul_right _ _)
      omega
    refine ⟨v,ho,?_,hp,(show P x ↔ P (23+27*t) by rw [e]; exact siete t).trans he⟩
    exact e.symm ▸ (limite_siete a b).mpr hs

theorem reduccion_par :
    Collatz ↔ ∀ x, 0<x → x%4=0 → queda x → P x := by
  constructor
  · intro c x hx _ _
    exact identicos_trans ((llega_a_1_iff _).mp (c x hx))
      (identicos_symm ((llega_a_1_iff _).mp (c (3*x+2) (by omega))))
  intro h
  have pares : ∀ x, 0<x → x%2=0 → P x := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx he
      by_cases f : x%4=2
      · exact fusion f
      by_cases l : queda x
      · exact h x hx (by omega) l
      obtain ⟨v,hv,lt,hp,e⟩ := acorta l
      exact e.mpr (ih v lt hv hp)
  apply ley_implica_collatz
  intro n hn
  by_cases e : n%2=0
  · exact ley_fuera_de_3_y_7 n hn (by omega) (by omega)
  let x := n/2
  have a : 0<x := by unfold x; omega
  obtain ⟨s,q,v,_,_,_,hv,hp,eq⟩ := par_siguiente a
  have b := adelante 1 n
  rw [iterar,iterar,Salidas.paso (3*x+2) (by unfold x; omega)] at b
  exact ⟨x,a,by unfold x; omega,identicos_trans b (identicos_symm (eq.mpr (pares v hv hp)))⟩

def Gana (y : Nat) : Prop :=
  ∃ s q v : Nat, y+1=2^s*q ∧ q%2=1 ∧ v+1=3^s*q ∧ v%4=2

theorem por_fusion {y : Nat} (h : Gana y) : P y := by
  obtain ⟨s,q,v,a,_,b,c⟩ := h
  have iz := repetir vuelta1 s y q a
  have de := repetir vuelta1 s (3*y+2) (3*q) (by rw [Nat.mul_left_comm,←a]; omega)
  rw [Nat.one_mul] at iz de
  rw [Nat.mul_left_comm] at de
  unfold P
  rw [mover y _ s,show iterar s y=v by omega,show iterar s (3*y+2)=3*v+2 by omega]
  exact fusion c

def abierta (x : Nat) : Prop :=
  queda x ∧ (∀ t, x=56+64*t → ¬Gana (8+9*t)) ∧
            (∀ t, x=108+128*t → ¬Gana (23+27*t))

theorem reduccion_ambas :
    Collatz ↔ ∀ x, 0<x → x%4=0 → abierta x → P x := by
  rw [reduccion_par]
  constructor
  · exact fun h x hx he a => h x hx he a.1
  intro h x hx he q
  by_cases a : ∃ t, x=56+64*t ∧ Gana (8+9*t)
  · obtain ⟨t,rfl,b⟩ := a
    exact (seis t).mpr (por_fusion b)
  by_cases b : ∃ t, x=108+128*t ∧ Gana (23+27*t)
  · obtain ⟨t,rfl,c⟩ := b
    exact (siete t).mpr (por_fusion c)
  exact h x hx he ⟨q, fun t e c => a ⟨t,e,c⟩, fun t e c => b ⟨t,e,c⟩⟩

#print axioms seis
#print axioms siete
#print axioms par_siguiente
#print axioms fusion
#print axioms limite_seis
#print axioms limite_siete
#print axioms acorta
#print axioms reduccion_par
#print axioms por_fusion
#print axioms reduccion_ambas
end Intercambios
