import ColaAlta
import Escala
import Mathlib.Data.Finset.Card

/-!
  De una palabra contada a una clase del mismo parámetro original.
  El visitante es positivo y emplea exactamente un paso de T.
-/
namespace TablaAlta
open Salidas SegundaVuelta

variable {a b n y i k x d e g m u : ℕ} {r : Bool}

def Uno (n y k : ℕ) : Prop :=
  ∃ j, j≤k ∧ Alta n y j ∧ ∃ m, 0<m ∧ m<n ∧ T m=iterar j y

theorem Uno.previo (h : Uno n (T y) k) (hy : n≤y) : Uno n y (k+1) := by
  obtain ⟨j,hj,hc,m,hm,hm',ht⟩ := h
  refine ⟨j+1,by omega,?_,m,hm,hm',ht⟩
  intro p hp
  cases p with
  | zero => exact hy
  | succ p => exact hc p (by omega)

theorem Uno.desde (h : Uno n y k) (p : ℕ) (he : iterar p n=y) : Socio n := by
  obtain ⟨j,_,_,m,hm,hp,ht⟩ := h
  exact ⟨m,hm,hp,p+j,1,by rw [sumar,he,←ht];rfl⟩

def Buena (k a b n y i : ℕ) : Prop :=
  i<2^k ∧ ∃ J, ∀ j, J≤j →
    let t := i+2^k*j
    Uno (n+b*t) (y+a*t) k

theorem grande (k j i : ℕ) : j ≤ i+2^k*j := by
  have p := Nat.mul_le_mul_right j (show 1≤2^k from Nat.pow_pos (by decide))
  rw [one_mul] at p
  omega

theorem directa (h : b<a) (g : 2*a<3*b) (hy : y%3=2) (ha : a%3=0)
    (hi : i<2^k) (n : ℕ) : Buena k a b n y i := by
  refine ⟨hi,n+2*y+1,?_⟩
  intro j hj
  let t := i+2^k*j
  have ht : n+2*y+1≤t := le_trans hj (grande _ _ _)
  have hc : n+b*t≤y+a*t := TrasCorte.ampliar h (by omega)
  have hl : 2*(y+a*t)<3*(n+b*t) := by
    have f := Nat.mul_le_mul_right t g
    rw [Nat.succ_mul,mul_assoc,mul_assoc] at f
    rw [mul_add,mul_add 3]
    omega
  have hr : (y+a*t)%3=2 := by rw [Nat.add_mod,Nat.mul_mod,ha,hy,zero_mul];rfl
  refine ⟨0,by omega,?_,2*((y+a*t)/3)+1,by omega,?_,?_⟩
  · intro l h0
    rw [show l=0 by omega,iterar]
    exact hc
  · change 2*((y+a*t)/3)+1 < n+b*t
    omega
  · rw [iterar]
    change T (2*((y+a*t)/3)+1)=y+a*t
    exact Salidas.paso _ (by omega)

theorem traer (h : b<a) (he : e≤1)
    (hv : ∀ t : ℕ, T (y+a*(e+2*t))=T (y+a*e)+g*t)
    (hi : Buena k g (2*b) (n+b*e) (T (y+a*e)) i) :
    Buena (k+1) a b n y (e+2*i) := by
  obtain ⟨hs,J,p⟩ := hi
  refine ⟨by rw [pow_succ];omega,J+n,?_⟩
  intro j hj
  let t := i+2^k*j
  have ht : n≤t := le_trans (by omega : n≤j) (grande _ _ _)
  have q := p j (by omega)
  change Uno (n+b*e+2*b*t) (T (y+a*e)+g*t) k at q
  rw [←hv,show n+b*e+2*b*t=n+b*(e+2*t) by ring] at q
  dsimp only
  rw [show e+2*i+2^(k+1)*j=e+2*t by unfold t;rw [pow_succ];ring]
  exact q.previo (TrasCorte.ampliar h (by omega))

def resto (r : Bool) : ℕ := if r then 2 else 1

theorem hijoPar (hr : y%3=resto r) (ha : a%3=0) (he : (y+a*e)%2=0) :
    T (y+a*e)%3=resto (!r) ∧
    ∀ t, T (y+a*(e+2*t))=T (y+a*e)+a*t := by
  have hy : (y+a*e)%3=resto r := by
    rw [Nat.add_mod,Nat.mul_mod,ha,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,hr]
  unfold T
  rw [ite_eq_left he]
  constructor
  · cases r <;> simp [resto] at hy ⊢ <;> omega
  · intro t
    rw [show y+a*(e+2*t)=y+a*e+2*(a*t) by ring,ite_eq_left (by omega)]
    omega

theorem hijoImpar (he : (y+a*e)%2=1) :
    T (y+a*e)%3=resto true ∧
    ∀ t, T (y+a*(e+2*t))=T (y+a*e)+3*a*t := by
  unfold T
  rw [ite_eq_right (by omega : (y+a*e)%2≠0)]
  constructor
  · change _=2
    omega
  · intro t
    rw [show y+a*(e+2*t)=y+a*e+2*(a*t) by ring,ite_eq_right (by omega),mul_assoc 3]
    omega

#print axioms Uno.desde
#print axioms directa
#print axioms traer
end TablaAlta
