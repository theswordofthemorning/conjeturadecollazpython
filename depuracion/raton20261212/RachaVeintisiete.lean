/- Verificación de la reunión de la fila 27 con repetición arbitraria.
   Los mínimos y la unicidad se comprueban aparte en rachas_filas.py. -/
import InicioTernario

namespace RachaVeintisiete
open Salidas TresUnos UnPasoMas MapaFamilias InicioTernario

theorem racha_peso {a x w : Nat} (hx : x+1=2^a*w) : peso a x = a := by
  induction a generalizing x w with
  | zero => rfl
  | succ a ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hx
    have hv : T x + 1 = 2^a*(3*w) := by
      rw [Nat.mul_left_comm]
      unfold T; split <;> omega
    rw [peso, ih hv]
    omega

theorem pares (m x : Nat) : iterar m (2^m*x) = x ∧ peso m (2^m*x) = 0 := by
  induction m with
  | zero => simp [iterar,peso]
  | succ m ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,iterar,peso]
    have h : T (2*(2^m*x)) = 2^m*x := by unfold T; simp
    rw [h]
    simp [ih]

theorem peso_traslado (j x v : Nat) :
    peso j (x+2^j*v)=peso j x := by
  induction j generalizing x v with
  | zero => rfl
  | succ j ih =>
    have h := trasladar 1 x (2^j*v)
    have hh : T (x+2^(j+1)*v) = T x+2^j*(3^(x%2)*v) := by
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (2^j)]
      simpa [peso,iterar] using h
    rw [peso,peso,hh,ih,Nat.pow_succ',Nat.mul_assoc]
    omega

theorem bloque {x y v : Nat} (hx : x+1=3^9*(518351+2^19*v))
    (hy : y+1=518351+2^19*v) :
    iterar 19 x+1=175142+3^11*v ∧
    iterar 19 y+1=3*(175142+3^11*v) ∧ peso 19 x=2 ∧ peso 19 y=12 := by
  have hx' : x = 10202702732+2^19*(3^9*v) := by omega
  have hy' : y = 518350+2^19*v := by omega
  rw [hx',hy',trasladar,trasladar]
  have h1 : iterar 19 10202702732 = 175141 ∧ peso 19 10202702732 = 2 := by decide
  have h2 : iterar 19 518350 = 525425 ∧ peso 19 518350 = 12 := by decide
  rw [peso_traslado,peso_traslado,h1.1,h1.2,h2.1,h2.2]
  omega

theorem final {x y a w v : Nat}
    (hx : x+1=2^a*w) (hy : y+1=3*(2^a*w)) (hw : 3^a*w=4*v+3) :
    iterar (a+2) x = iterar (a+2) y ∧ peso (a+2) x=a+1 ∧ peso (a+2) y=a := by
  have h1 := racha hx
  rw [Nat.mul_left_comm] at hy
  have h2 := racha hy
  rw [Nat.mul_left_comm,hw] at h2
  rw [sumar,sumar,peso_suma,peso_suma,racha_peso hx,racha_peso hy,show iterar a x=4*v+2 by omega,
      show iterar a y=12*v+8 by omega]
  simp only [iterar,peso]
  have h3 : T (4*v+2)=2*v+1 := by unfold T; split <;> omega
  have h4 : T (12*v+8)=6*v+4 := by unfold T; split <;> omega
  rw [h3,h4]
  unfold T
  split <;> split <;> omega

theorem encuentro {k l u n v a w c : Nat}
    (hk : 72+243*k=2^(u+10)*n) (hl : 16*l+8=3*k)
    (hv : 3^(u+1)*n=518351+2^19*v) (ha : 175142+3^11*v=2^a*w)
    (hc : 3^a*w=4*c+3) :
    l < k ∧ iterar (5+(u+10)+19+(a+2)) (familia 27 k) =
            iterar (5+(6+u)+19+(a+2)) (familia 27 l) ∧
    peso (u+10+19+(a+2)) (iterar 5 (familia 27 k)) = u+10+a+3 ∧
    peso (6+u+19+(a+2)) (iterar 5 (familia 27 l)) = u+10+a+2 := by
  have hp : ∀ j, iterar 5 (familia 27 j) = 71+243*j := by
    intro j
    rw [cinco,show iterar 5 27 = 71 by decide,show peso 5 27=4 by decide]
  have hy : 71+243*l+64 = 64*(2^u*(3*n)) := by
    rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm (2^u)] at hk
    rw [Nat.mul_left_comm (2^u)]
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 2^u*(3*n) by omega)
  have hL : 71+243*l = 2^6*b := by omega
  have hK : 71+243*k+1=2^(u+10)*n := by omega
  have h1 := racha hK
  have h2 := racha (show b+1=2^u*(3*n) by omega)
  rw [← Nat.mul_assoc, ← Nat.pow_succ, hv] at h2
  rw [show u+10=9+(u+1) by omega, Nat.pow_add, Nat.mul_assoc, hv,
      show 9+(u+1)=u+10 by omega] at h1
  obtain ⟨h3,h4,hw1,hw2⟩ := bloque h1 h2
  rw [ha] at h3 h4
  obtain ⟨he,h5,h6⟩ := final h3 h4 hc
  refine ⟨by omega,?_,?_⟩
  · rw [sumar _ (a+2), sumar _ (a+2) (familia _ l), sumar _ 19, sumar _ 19 (familia _ l),
        sumar 5, sumar 5, hp, hp, sumar 6, hL, (pares 6 b).1]
    exact he
  rw [hp,hp,hL]
  constructor
  · rw [peso_suma, peso_suma (u+10), racha_peso hK, sumar _ 19]
    omega
  · rw [peso_suma,peso_suma (6+u),peso_suma 6, sumar _ 19, sumar 6,
        (pares 6 b).1,(pares 6 b).2,racha_peso (show b+1=2^u*(3*n) by omega)]
    omega

#print axioms encuentro
end RachaVeintisiete
