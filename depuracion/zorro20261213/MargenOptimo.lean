/- Constante óptima en diezmilésimas en el primer sitio para cada presupuesto. -/
import MargenEjemplo
namespace Franjas.Margen
open Salidas Reinicios AlturaVecinas Capas Simultanea
set_option maxHeartbeats 7000000

theorem leer {n k x y : Nat} (g : tabla n k x y) (hk : k≤2486) (i : Nat) (h : i≤k) :
    fila n (2486-k+i) (iterar i x) (iterar i y) := by
  induction k generalizing i x y with
  | zero =>
    rw [show i=0 by omega,iterar,iterar]
    exact g
  | succ k ih =>
    simp only [tabla,Bool.and_eq_true] at g
    cases i with
    | zero =>
      rw [iterar,iterar,show 2486-(k+1)+0=2485-k by omega]
      exact g.1
    | succ i =>
      rw [show 2486-(k+1)+(i+1)=2486-k+i by omega,iterar,iterar]
      exact ih g.2 (by omega) i (by omega)

def Garantia (J q : Nat) :=
  ∀ n h i, 0<n → Llega n n (n+1) 0 0 h → i≤h → Visita n i J →
    (∀ j<i, ¬Visita n j J) →
      ∃ j m b, j≤J ∧ j≤i ∧ 0<m ∧ m<n%2^i ∧ 0<b ∧ b≤2^i ∧
        ∀ t, 10000*(m+b*t)<q*(n%2^i+2^i*t) ∧ iterar j (m+b*t)=iterar i (n%2^i+2^i*t)

theorem ejemplo {n J : Nat} (hn : 0<n) (a : 4≤J) (b : J≤15)
    (g : tabla n 2486 n (n+1)) (y : iterar 2486 n=iterar 2486 (n+1) ∧
      peso 2486 n=peso 2486 (n+1)) :
    Llega n n (n+1) 0 0 2486 ∧ (∀ i<2486, iterar i n≠iterar i (n+1)) ∧
    Visita n 2445 J ∧ (∀ j<2445, ¬Visita n j J) ∧
    ∀ j≤J, ∀ u, iterar j u=iterar 2445 n → 8964*n<10000*u := by
  have r (i : Nat) (h : i≤2486) := leer g (Nat.le_refl _) i h
  simp only [Nat.sub_self,Nat.zero_add,fila,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at r
  have l : Llega n n (n+1) 0 0 2486 := by
    refine ⟨?_,y.1,by simpa using y.2⟩
    intro i h
    obtain ⟨⟨⟨⟨⟨p,q⟩,z⟩,_⟩,_⟩,_⟩ := r i h
    exact ⟨p,q,z⟩
  have m := r 2445 (by decide)
  obtain ⟨⟨t,z⟩,f⟩ := m.2.resolve_left (by omega)
  refine ⟨l,fun i hi => (r i (by omega)).1.1.2.resolve_left (by omega),?_,?_,?_⟩
  · exact ⟨2445,by decide,4,by omega,_,by omega,z,
      (cuatro _).trans (by omega)⟩
  · intro j hj v
    have w := (primerasVisitas hn l (by omega : j≤2486)).2.mpr (subir b v)
    obtain ⟨i,h,k,d,u,_,c,e⟩ := w
    have s := (r i (by omega)).1.2.resolve_left (by omega)
    exact Nat.not_le_of_lt c (excluye s d e)
  intro j p u e
  have := excluye f (Nat.le_trans p b) e
  omega

set_option exponentiation.threshold 2500 in
theorem optimo {J q : Nat} (a : 4≤J) (b : J≤15) :
    Garantia J q ↔ 8965≤q := by
  constructor
  · intro g
    have hn : 0<origen := by decide
    obtain ⟨l,_,v,e,c⟩ := ejemplo hn a b lista fusion
    obtain ⟨j,m,u,t,_,_,_,_,_,p⟩ := g origen 2486 2445 hn l (by decide) v e
    have d := p (origen/2^2445)
    rw [Nat.mod_add_div] at d
    have z := c j t _ d.2
    apply Nat.le_of_not_lt
    intro bad
    have f := Nat.mul_le_mul_right origen (by omega : q≤8964)
    exact Nat.not_le_of_lt z (Nat.le_trans (Nat.le_of_lt d.1) f)
  intro h n H i hn l k v e
  obtain ⟨j,m,u,hj,d,p,t,w,z,y⟩ := (primerSitio hn l k a b v e).2
  refine ⟨j,m,u,hj,d,p,by omega,w,by omega,fun r => ⟨?_,y r⟩⟩
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right _ h)
  have s := Nat.mul_le_mul_right r (Nat.le_of_lt z)
  rw [Nat.mul_assoc 2000,Nat.mul_assoc 1793] at s
  rw [Nat.mul_add,Nat.mul_add 8965]
  omega

#print axioms ejemplo
#print axioms optimo
end Franjas.Margen
