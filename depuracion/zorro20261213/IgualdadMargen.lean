/- La ordenada 462 no admite incremento para el presupuesto de cuatro pasos. -/
import VisitaMargen
namespace Franjas.Margen.Ejemplo
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def n := 873301515008804598311682055398228461321335443859285928682286134647356387141508091
def m := 866961212320805443649907755320471878932420189579589984522815956821675298399109115
def M := 8220076679782451613865792050445955592840724760458334668068180923938847273710071626

def inversas : Nat → Nat → Nat → Bool
  | 0,i,x => n≤x || (i==237 && x==m)
  | k+1,i,x => n≤x && inversas k i (2*x) && (x%3 != 2 || inversas k i ((2*x-1)/3))

theorem unico {k i x j u : Nat} (g : inversas k i x) (h : j≤k)
    (b : u<n) (e : iterar j u=x) : i=237 ∧ u=m ∧ j=k := by
  induction k generalizing x j with
  | zero =>
    rw [show j=0 by omega,iterar] at e
    simp only [inversas,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at g
    omega
  | succ k ih =>
    simp only [inversas,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at g
    cases j with
    | zero => rw [iterar] at e; omega
    | succ j =>
      rw [(ultimo j u).1] at e
      have a := marcha (iterar j u)
      rw [e] at a
      have d : i=237 ∧ u=m ∧ j=k := by
        rcases a with ⟨_,l⟩|⟨_,l⟩
        · exact ih g.1.2 (by omega) l
        · rcases g.2 with r|r
          · omega
          · exact ih r (by omega) (by omega)
      omega

def alturas (x y : Nat) : Bool := n≤x && x≤M && y≤M

def recorre : Nat → Nat → Nat → Bool
  | 0,x,y => alturas x y
  | k+1,x,y => alturas x y && (k==262 || y != x+1) && inversas 4 (262-k) x &&
      recorre k (T x) (T y)

set_option maxHeartbeats 15000000 in
theorem filas : recorre 263 n (n+1) = true := by decide +kernel

theorem lectura {k x y : Nat} (g : recorre k x y) (hk : k≤263) (i : Nat) (h : i≤k) :
    alturas (iterar i x) (iterar i y) ∧
    (i<k → (263-k+i=0 ∨ iterar i y≠iterar i x+1) ∧ inversas 4 (263-k+i) (iterar i x)) := by
  induction k generalizing i x y with
  | zero =>
    rw [show i=0 by omega,iterar,iterar]
    exact ⟨g,by omega⟩
  | succ k ih =>
    simp only [recorre,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at g
    cases i with
    | zero =>
      rw [iterar,iterar,show 263-(k+1)+0=262-k by omega]
      exact ⟨g.1.1.1,fun _ => ⟨by have := g.1.1.2; omega,g.1.2⟩⟩
    | succ i =>
      rw [show 263-(k+1)+(i+1)=263-k+i by omega]
      have w := ih g.2 (by omega) i (by omega)
      exact ⟨w.1,fun a => w.2 (by omega)⟩

theorem igualdad :
    1<n ∧ MarcoHasta n 263 M ∧ iterar 225 (n+1)=M ∧ En n 263 Vecinos ∧
    (∀ i, 0<i → i<263 → ¬En n i Vecinos) ∧
    0<m ∧ m<n ∧ iterar 4 m=iterar 237 n ∧ 27*M=256*m+462 ∧
    (∀ i<263, ∀ u<n, ∀ j≤4, iterar j u=iterar i n → i=237 ∧ u=m ∧ j=4) := by
  have h := lectura filas (by decide)
  refine ⟨by decide +kernel,?_,by decide +kernel,?_,?_,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_⟩
  · intro i hi
    have := (h i hi).1
    simp only [alturas,Bool.and_eq_true,decide_eq_true_eq] at this
    exact ⟨this.1.1,this.1.2,this.2⟩
  · unfold En Vecinos
    decide +kernel
  · intro i a b v
    rcases ((h i (by omega)).2 b).1 with g|g
    · omega
    exact g v.2
  · intro i hi u hu j hj e
    have d := ((h i (by omega)).2 hi).2
    rw [show 263-263+i=i by omega] at d
    exact unico d hj hu e

#print axioms igualdad
end Franjas.Margen.Ejemplo
