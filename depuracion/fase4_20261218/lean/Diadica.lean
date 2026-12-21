import BandasLibres

/- Control simultáneo de 2^E (Z+1)-μ para todos los enteros
   μ entre 1 y 2^E. Conservar E en el precio del visitante. -/
namespace Diadica
open Salidas Reinicios PrecioLibre BandasLibres

def entrada (E Z U : Nat) : Prop :=
  ∃ μ, 1≤μ ∧ μ≤2^E ∧ U+μ=2^E*(Z+1)

def limpia (j w u x Z : Nat) : Prop :=
  ∀ E U, entrada E Z U →
    ∀ f y, iterar f y=U → peso f y≤w+u → ¬precio j w (f+E) (peso f y) x y

theorem cota (d n : Nat) :
    n ≤ 2^(d-(UltimoImpar.imp d n).length) * UltimoImpar.seguir d n := by
  induction d generalizing n with
  | zero => simp [UltimoImpar.imp, UltimoImpar.seguir]
  | succ d ih =>
    have a:=ih (UltimoImpar.F n)
    rw [UltimoImpar.imp, UltimoImpar.seguir]
    split
    next h =>
      have e : n=2*UltimoImpar.F n := by simp [UltimoImpar.F,h]; omega
      have g:=Nat.mul_le_mul_left 2 a
      rw [←e,←Nat.mul_assoc,← @Nat.pow_succ' 2] at g
      refine Nat.le_trans g ?_
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      have l : ∀ i x, (UltimoImpar.imp i x).length≤i := by
        intro i
        induction i with
        | zero => simp [UltimoImpar.imp]
        | succ i ih =>
          intro x
          rw [UltimoImpar.imp]
          have :=ih (UltimoImpar.F x)
          split
          · omega
          rw [List.length_cons]
          omega
      have := l d (UltimoImpar.F n)
      omega
    next h =>
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      apply Nat.le_trans _ a
      unfold UltimoImpar.F
      split <;> omega

theorem volver {h Z E U : Nat} (b : banda h Z (iterar E U))
    (p : peso E U=h) : entrada E Z U := by
  obtain ⟨M,l,t,q⟩:=b
  have r : U<2^E*(Z+1) := by
    have s:=Nat.mul_lt_mul_of_pos_left (by omega : iterar E U<3^h*(Z+1))
      (Nat.pow_pos (n:=E) (by decide : 0<2))
    rw [Nat.mul_left_comm,←p] at s
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (GiroMinimo.piso E U) s)
  let μ:=2^E*(Z+1)-U
  have eq : U+μ=2^E*(Z+1) := Nat.add_sub_of_le (Nat.le_of_lt r)
  obtain ⟨a,v,_⟩:=UltimoImpar.mismo E eq
  rw [p] at v a
  have e : UltimoImpar.seguir E μ=M := by omega
  have d:=cota E μ
  rw [a,e] at d
  have k:=Nat.le_trans d (Nat.mul_le_mul_left _ t)
  rw [←Nat.pow_add,Nat.sub_add_cancel (by rw [←p]; exact UltimoImpar.tope _ _)] at k
  exact ⟨μ,by omega,k,eq⟩

theorem cortar {d h y : Nat} (t : h≤peso d y) :
    ∃ f E, d=f+E ∧ peso E (iterar f y)=h := by
  induction d generalizing y with
  | zero =>
    rw [peso] at t
    exact ⟨0,0,rfl,by simp [peso]; omega⟩
  | succ d ih =>
    by_cases e : h=peso (d+1) y
    · exact ⟨0,d+1,by omega,e.symm⟩
    rw [peso] at e t
    obtain ⟨f,E,k,l⟩:=ih (y:=T y) (by omega)
    exact ⟨f+1,E,by omega,l⟩

theorem impares {d j w x y h : Nat} (a : 2^j<3^w)
    (g : precio j (w+h) d (peso d y) x y) : h≤peso d y := by
  apply Nat.le_of_not_gt
  intro l
  have t:=Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right a
    (Nat.pow_pos (n:=peso d y) (by decide : 0<3)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt l)))
  rw [←Nat.pow_add] at t
  exact Nat.not_le_of_gt t (Nat.le_trans (Nat.le_mul_of_pos_left _
    (Nat.pow_pos (n:=d) (by decide : 0<2))) g.1)

theorem seguro {j w u x Z : Nat} (a : 2^j<3^w) (b : limpia j w u x Z) :
    BandasLibres.libre j w u x Z := by
  rintro h V s ⟨d,y,t,l,g⟩
  obtain ⟨f,E,k,p⟩:=cortar (impares a g)
  subst d
  rw [IntervaloVisita.suma,p] at l g
  rw [←t,sumar] at s
  apply b E _ (volver s p) f y rfl (by omega)
  apply (precio_mas (m:=0) (b:=h)).mp
  exact g

#print axioms cota
#print axioms volver
#print axioms seguro
end Diadica
