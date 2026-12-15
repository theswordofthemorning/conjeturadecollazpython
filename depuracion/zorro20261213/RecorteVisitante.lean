/- Si al quitar el comienzo del visitante queda un menor de coste
   admisible, sus tres pasos adicionales no pueden ser obligatorios. -/
import ResiduosExtremos
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5000000
attribute [local irreducible] iterar peso T

theorem recorte {n m H i j : Nat} (v : Forzada n m H)
    (e : i+j=H+3) (p : 0<i) (b : 2^j*3^peso i m≤9*2^H) :
    n≤iterar i m := by
  obtain ⟨q,_,_,_,a,s⟩ := v
  have w := Tardia.exponente a rfl
  have u := a.1
  rw [←e,sumaPesos] at w
  rw [←e,Salidas.sumar] at u
  have f : Alcanza H (peso H n+2) (iterar H n) (iterar i m) j := by
    refine ⟨u,by omega,?_⟩
    rw [show peso H n+2-peso j (iterar i m)=peso i m by omega]
    exact b
  apply Nat.le_of_not_gt
  intro l
  have := s _ _ (iterarPos q i) l f
  omega

theorem costePrefijo {i j H w : Nat} (e : i+j=H+3) :
    2^j*3^w≤9*2^H ↔ 8*3^w≤9*2^i := by
  have a : 2^i*(2^j*3^w)=2^H*(8*3^w) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,e,Nat.pow_add 2 H 3,Nat.mul_assoc]
  have b : 2^i*(9*2^H)=2^H*(9*2^i) := by ac_rfl
  constructor
  · intro g
    have c := Nat.mul_le_mul_left (2^i) g
    rw [a,b] at c
    exact Nat.le_of_mul_le_mul_left c (Nat.two_pow_pos _)
  · intro g
    have c := Nat.mul_le_mul_left (2^H) g
    rw [←a,←b] at c
    exact Nat.le_of_mul_le_mul_left c (Nat.two_pow_pos _)

theorem menorEnPie {n m H i : Nat} (v : Forzada n m H) (l : i≤H+3) :
    m≤iterar i m := by
  have a := Vigentes.pendiente i m
  by_cases r : 2^i≤3^peso i m
  · exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right _ r) a) (Nat.two_pow_pos _)
  have p : 0<i := by
    apply Nat.lt_of_not_ge
    intro he
    rw [show i=0 by omega,peso] at r
    omega
  have e := Nat.add_sub_of_le l
  exact Nat.le_trans (Nat.le_of_lt v.2.1) (recorte v e p ((costePrefijo e).mpr (by omega)))

theorem origenEnPie {n m H i : Nat} (v : Forzada n m H) (l : i≤H) :
    n≤iterar i n := by
  have a := Vigentes.pendiente i n
  by_cases r : 2^i≤3^peso i n
  · exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right _ r) a) (Nat.two_pow_pos _)
  have x := iterarPos (Nat.lt_trans v.1 v.2.1) i
  have t : Alcanza i (peso i n+2) (iterar i n) (iterar i n) 0 := by
    unfold Alcanza
    rw [iterar,peso,Nat.sub_zero,Nat.pow_zero,Nat.one_mul,Nat.pow_add 3]
    exact ⟨rfl,by omega,by omega⟩
  apply Nat.le_of_not_gt
  intro b
  rcases Nat.eq_or_lt_of_le l with rfl|e
  · have := v.2.2.2.2.2 _ _ x b t
    omega
  exact v.2.2.2.1 _ e (daDirecta ⟨_,0,x,b,t⟩)

#print axioms recorte
#print axioms menorEnPie
#print axioms origenEnPie
end RamaImpar.Extremos
