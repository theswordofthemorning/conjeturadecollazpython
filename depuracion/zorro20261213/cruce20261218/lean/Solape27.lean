import Primera27

/-!
  Un socio presente en la izquierda elegida sigue disponible en el
  centro o en la izquierda que se elige más adelante. Se transportan
  también las pendientes para medir la intersección con la criba a 30.
-/
namespace Citas
open Salidas Reinicios Tardio27 PrecioLateral BandaImpar

variable {x s k : ℕ} {f : Fila}

theorem arrastrar (e : Elige x s) (hs : s=0) (j : ℕ) :
    (iterar j (x/3) = iterar j x ∧ peso j (x/3) = peso j x+1) ∨
    (Elige (iterar j x) 0 ∧ iterar j (x/3) = iterar j x/3 ∧
      peso j (x/3) = peso j x) := by
  subst s
  induction j generalizing x with
  | zero => exact Or.inr ⟨e,rfl,rfl⟩
  | succ j ih =>
    rw [iterar,iterar,peso,peso]
    generalize hu : 0=u at e
    cases e with
    | decide _ h =>
      have ht : T (x/3)=T x := by unfold T; split_ifs <;> omega
      rw [ht]
      exact Or.inl ⟨rfl,by omega⟩
    | sigue _ _ h he =>
      subst u
      have ht : T (x/3)=T x/3 := espera h 0
      rw [ht]
      rcases ih he with ⟨a,b⟩ | ⟨a,b,c⟩
      · exact Or.inl ⟨a,by omega⟩
      · exact Or.inr ⟨a,b,by omega⟩

theorem solape (ok : bien f=true) (h : seleccion f k) :
    let n := N f k
    let a := socio f k
    0 < a ∧ a < n ∧
    ((iterar 3 a = iterar 30 n ∧ peso 30 n = 17 + peso 3 a) ∨
     (Elige (iterar 30 n) 0 ∧ iterar 3 a = iterar 30 n/3 ∧
      peso 30 n = 18 + peso 3 a)) := by
  obtain ⟨_,ha,han,_,hx,hw⟩ := Tardio27.alzar ok k
  have w := arrastrar (cuando.mpr h) rfl 3
  rw [show (3*socio f k+2)/3=socio f k by omega] at w
  dsimp only
  refine ⟨ha,han,?_⟩
  rw [show 30=27+3 by rfl,sumar,FechaImpar.junta,hx,hw]
  rcases w with ⟨a,b⟩ | ⟨a,b,c⟩
  · exact Or.inl ⟨a,by omega⟩
  · exact Or.inr ⟨a,b,by omega⟩

theorem pendiente (ok : bien f=true) (h : seleccion f k) :
    let n := N f k
    let a := socio f k
    (iterar 3 a = iterar 30 n ∧ 3^peso 30 n*2^3 < 3^peso 3 a*2^30) ∨
    (Elige (iterar 30 n) 0 ∧ iterar 3 a = iterar 30 n/3 ∧
      3^peso 30 n*2^3 < 3^(peso 3 a+1)*2^30) := by
  dsimp only
  rcases (solape ok h).2.2 with ⟨e,w⟩ | ⟨s,e,w⟩
  · refine Or.inl ⟨e,?_⟩
    rw [w,pow_add,mul_comm (3^17),mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
  · refine Or.inr ⟨s,e,?_⟩
    rw [w,pow_add,pow_succ _ (peso 3 _),mul_comm (3^18),mul_assoc,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)

#print axioms arrastrar
#print axioms solape
#print axioms pendiente
end Citas
