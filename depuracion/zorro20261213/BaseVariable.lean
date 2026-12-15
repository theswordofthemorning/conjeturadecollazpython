/- En el corte inicial sólo sobrevive R=D=2. Esa visita se traduce
   exactamente en un visitante del derecho de tipo dos. -/
import RelojesVariables
import AnclasLotes
import AntesBloque
import MarcaBloque
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem sinDosRaiz {n : Nat} (p : n%589824 ∈ QuinceMenos.pendientes) : SinDos n 16 := by
  obtain ⟨t,b,u⟩ := ajustar (iterar 16 n+1) 0 (3^(peso 16 n+2)) 1 (imparTres _)
  let z := n+9*2^16*t
  have g : z%589824 ∈ QuinceMenos.pendientes := by
    rwa [show z%589824=n%589824 by unfold z; omega]
  have v : iterar 16 z+1=2^1*b := by
    unfold z
    rw [(alzarNueve 16 n t).1]
    omega
  exact bajaDos (t:=t) (antesImpar (by omega : iterar 16 z%2=1) (antesBloque g (by decide) v))

theorem anclaUnica {n m j r k D : Nat} (v : Alineada n 16 m j r k D)
    (h : 11≤peso 16 n) (l : 4*D<5*2^k) : 2^k=2 ∧ D=2 := by
  have a := v.zona.grande
  have i : 1≤k := by by_cases t : k=0; · subst k; omega
                     omega
  have b : j+k≤peso j m+6 := by
    have q := Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : 2≤3) (peso 16 n+2-peso j m))) v.coste
    rw [←Nat.pow_add] at q
    have f := v.pesoCabe
    apply Nat.le_of_not_gt
    intro t
    have g := Nat.pow_le_pow_right (n:=2) (by decide)
      (show 20≤j+k+(peso 16 n+2-peso j m) by omega)
    omega
  have k6 : k≤6 := by have := cantidad j m; omega
  by_cases t : D=2^k
  · have := v.zona.mismo t
    exact ⟨this,by omega⟩
  have z := anclasListas i k6
  unfold listaAncla at z
  have f := List.all_eq_true.mp z D (List.mem_range.mpr (by omega))
  rw [if_pos (And.intro v.zona.piso (And.intro (sueloSiempre v.zona)
    (And.intro l (And.intro t v.zona.ocho))))] at f
  have g : 2^(j+k)*3^11≤3^peso j m*2^16 := by
    have v1 := Nat.mul_le_mul_right (3^peso j m) v.coste
    rw [Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel v.pesoCabe] at v1
    have v2 := Nat.le_trans (Nat.mul_le_mul_left (2^(j+k)) (Nat.pow_le_pow_right
      (by decide : 0<3) (show 13≤peso 16 n+2 by omega))) v1
    rw [show (3:Nat)^13=3^11*9 by decide,←Nat.mul_assoc,
        show 9*2^16*3^peso j m=3^peso j m*2^16*9 by ac_rfl] at v2
    exact Nat.le_of_mul_le_mul_right v2 (by decide)
  rw [Nat.pow_add, Nat.mul_assoc] at g
  exact False.elim (leeRamas (t:=iterar 16 n) (by simp) v.altura (by omega) g h (by decide) f)

theorem descartaBase {n m j r k D : Nat} (v : Alineada n 16 m j r k D)
    (h : 11≤peso 16 n) (l : 4*D<5*2^k) (p : SinDos n 16) (m0 : 0<m) (mn : m<n) :
    False := by
  obtain ⟨eq,e⟩ := anclaUnica v h l
  have a := v.altura
  have w := v.pesoCabe
  have c := v.coste
  rw [eq,e] at a
  rw [Nat.pow_add,eq] at c
  apply p.2
  refine ⟨m,j+1,m0,mn,?_⟩
  unfold Alcanza
  rw [(AlturaVecinas.ultimo j m).1,(AlturaVecinas.ultimo j m).2,
      show iterar j m%2=1 by omega,Nat.add_sub_add_right,Nat.pow_succ 2 j]
  exact ⟨by unfold T; split <;> omega,by omega,c⟩

#print axioms sinDosRaiz
#print axioms anclaUnica
#print axioms descartaBase
end RamaImpar
