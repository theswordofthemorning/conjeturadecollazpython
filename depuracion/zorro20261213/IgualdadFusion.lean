/- Se alcanza la ordenada 8 incluso si se admite la fecha de fusión. -/
import VisitaFusion

namespace AlturaVecinas.Visita.Ejemplo
open Salidas Reinicios
set_option maxHeartbeats 4000000
set_option maxRecDepth 2048

def n := 132200098899740482555
def m := 130693354582390181031
def M := 1568320254988682172380

def fila (i x y : Nat) : Bool :=
  n≤x && x≤M && y≤M && (i==70 || x != y) &&
  (x%3 != 2 || 3*n+1≤2*x || (i==66 && 3*m+1==2*x))

def tabla : Nat → Nat → Nat → Bool
  | 0,x,y => fila 70 x y
  | k+1,x,y => fila (69-k) x y && tabla k (T x) (T y)

theorem lista : tabla 70 n (n+1) = true := by decide +kernel

theorem leer {k x y : Nat} (g : tabla k x y) (hk : k≤70) (i : Nat) (h : i≤k) :
    fila (70-k+i) (iterar i x) (iterar i y) := by
  induction k generalizing i x y with
  | zero =>
    rw [show i=0 by omega,iterar,iterar]
    exact g
  | succ k ih =>
    simp only [tabla,Bool.and_eq_true] at g
    cases i with
    | zero =>
      rw [iterar,iterar,show 70-(k+1)+0=69-k by omega]
      exact g.1
    | succ i =>
      rw [show 70-(k+1)+(i+1)=70-k+i by omega]
      exact ih g.2 (by omega) i (by omega)

theorem igualdad :
    1<n ∧ Marco n M 70 ∧ iterar 63 (n+1)=M ∧ Fusion n 70 ∧
    (∀ i<70, iterar i n≠iterar i (n+1)) ∧ ParAlto n 65 ∧
    0<m ∧ m<n ∧ T m=iterar 66 n ∧ 12*m+8=M ∧
    (∀ i≤70, ∀ u<n, T u=iterar i n → i=66 ∧ u=m) := by
  have h := leer lista (by decide)
  simp only [Nat.sub_self,Nat.zero_add,fila,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
  refine ⟨by decide +kernel,?_,by decide +kernel,?_,?_,?_,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_⟩
  · intro i hi
    have := h i hi
    omega
  · unfold Fusion
    decide +kernel
  · intro i hi
    have := h i (by omega)
    omega
  · unfold ParAlto
    decide +kernel
  · intro i hi u hu e
    have := h i hi
    have b := marcha u
    rw [e] at b
    unfold Paso at b
    omega

#print axioms igualdad
end AlturaVecinas.Visita.Ejemplo
