import CostoPar

/-!
  Al comparar dos progresiones podemos leer prefijos de longitud
  distinta antes de poner en común los bits del mismo parámetro.
-/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}
variable {C i d u z : ℕ} {U V F : ℕ → Prop}

def Nexo (C u z : ℕ) :=
  ∃ d : ℕ, 2^(C*d)≤u ∧ 2^(C*d)≤z ∧ u≤2^d*z ∧ z≤2^d*u ∧
    ∃ j≤d, ∃ k≤d, iterar j u = iterar k z

def Pasa (C : ℕ) (U V : ℕ → Prop) :=
  ∀ u z, Nexo C u z → U u → V z

theorem Nexo.inv (h : Nexo C u z) : Nexo C z u := by
  obtain ⟨d,h1,h2,h3,h4,j,hj,k,hk,e⟩ := h
  exact ⟨d,h2,h1,h4,h3,k,hk,j,hj,e.symm⟩

def plazo (n m : ℕ) := letras n m+4*n
def tipo (a j b : ℕ) : Pt := (peso j b+a,iterar j b)
def origen (a j b w i : ℕ) := b+2^j*(3^a*(w*i))
def compara (p : Pt) (w r i : ℕ) := cantidad p w*i+r

structure Marco (n a j b w : ℕ) : Prop where
  h : 1≤n
  hj : j+a≤n
  hb : b≤2^n
  impar : Odd w
  hw : w≤2^n

theorem Marco.nivel (h : Marco n a j b w) : (tipo a j b).1≤n :=
  Nat.add_le_add_right (show peso j b ≤ j by
    rw [←RelojesLibres.impares];exact CollatzLocal.Slide.count_le _ _) _ |>.trans h.hj

theorem Marco.inicio (h : Marco n a j b w) : (tipo a j b).2 ≤ 2^(5*n) := by
  refine (crece j b).trans ((Nat.mul_le_mul_left _ h.hb).trans ?_)
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := h.hj; omega)

theorem mismo (a j b w i : ℕ) :
    iterar j (origen a j b w i)=lift (tipo a j b) (w*i) := by
  unfold origen tipo lift
  simp only [(alzar _ _ _).1,pow_add,Nat.mul_assoc]

theorem mismo_base (p : Pt) (w r i : ℕ) :
    iterar (largo p) (compara p w r i) = lift (base (largo p) r) (w*i) := by
  have e : compara p w r i=r+2^largo p*(w*i) := by unfold compara cantidad;ring
  rw [e,(alzar _ _ _).1]
  rfl

theorem agrega (j k i : ℕ) : iterar (j+k) i=iterar k (iterar j i) := by
  induction j generalizing i with
  | zero => simp [iterar]
  | succ j ih => simp only [Nat.succ_add,iterar,ih]

theorem cita (e : juntas k (w*i) (tipo a j b) (base (largo (tipo a j b)) r)) :
    iterar (j+k) (origen a j b w i)=
      iterar (largo (tipo a j b)+k) (compara (tipo a j b) w r i) := by
  rw [agrega,agrega,mismo,mismo_base]
  exact (palabra e rfl).1

theorem Marco.altura (h : Marco n a j b w) (hi : 0 < i) :
    i ≤ origen a j b w i ∧ origen a j b w i ≤ 2^(4*n)*i := by
  have hw := h.impar.pos
  refine ⟨(Nat.le_mul_of_pos_left _ (by positivity : 0<w)).trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0<3^a)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0<2^j)).trans (Nat.le_add_left ..))),?_⟩
  have h1 : b ≤ 2^(3*n)*i :=
    (h.hb.trans (Nat.pow_le_pow_right (by decide) (by omega))).trans
      (Nat.le_mul_of_pos_right _ hi)
  have h2 : 2^j*(3^a*(w*i)) ≤ 2^(3*n)*i := by
    rw [←mul_assoc,←mul_assoc]
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by decide : 3≤4) a)) h.hw).trans ?_
    rw [show 4=2^2 by decide,←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := h.hj; omega)
  refine (add_le_add h1 h2).trans ?_
  rw [←two_mul,←Nat.mul_assoc,←pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := h.h; omega))

end
#print axioms Nexo.inv
#print axioms Marco.nivel
#print axioms Marco.inicio
#print axioms cita
#print axioms Marco.altura
end Longitud
