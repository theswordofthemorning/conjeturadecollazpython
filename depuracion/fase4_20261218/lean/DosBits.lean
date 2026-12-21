import CeroAislado

/- En la salida 0a se compara el error de los dos últimos pasos
   de las dos rutas. El índice de banda queda libre. -/
namespace DosBits
open Salidas Reinicios PrecioLibre BandasLibres UnSigno

theorem dos (U : Nat) :
    ∃ C, 4*(iterar 2 U+1)=3^peso 2 U*(U+1)+C ∧
      C≤3 ∧ (C=3 ↔ U%2=0) ∧ (peso 2 U=2 → C=0) := by
  have a : U%2=0 → 2*(T U+1)=U+2 := by unfold T; split <;> omega
  have b : U%2=1 → 2*(T U+1)=3*(U+1) := by unfold T; split <;> omega
  have c : T U%2=0 → 2*(T (T U)+1)=T U+2 := by
    by_cases h : T U%2=0
    · rw [show T (T U)=T U/2 by exact ite_eq_left h]; omega
    omega
  have d : T U%2=1 → 2*(T (T U)+1)=3*(T U+1) := by
    by_cases h : T U%2=1
    · rw [show T (T U)=(3*T U+1)/2 by exact ite_eq_right (by omega : T U%2≠0)]; omega
    omega
  rcases Nat.mod_two_eq_zero_or_one U with g|g <;>
    rcases Nat.mod_two_eq_zero_or_one (T U) with h|h
  · refine ⟨3,?_⟩; simp [iterar,peso,g,h]; omega
  · refine ⟨3,?_⟩; simp [iterar,peso,g,h]; omega
  · refine ⟨2,?_⟩; simp [iterar,peso,g,h]; omega
  · refine ⟨0,?_⟩; simp [iterar,peso,g,h]; omega

theorem cuatro {h : Nat} (a : 0<h) : 4*2^h < 3^(h+1) := by
  cases h with
  | zero => omega
  | succ n =>
    induction n with
    | zero => decide
    | succ n ih =>
      have :=ih (by omega)
      rw [Nat.pow_succ 2 (n+1), Nat.pow_succ 3 (n+1+1)]
      omega

theorem forma {Z a n v : Nat} (p : Z%2=0) (r : T Z%2=a) (z : Z+1=3^(n+2)*v) :
    4*(iterar 2 Z+1)=3^(n+2+a)*v+3 := by
  obtain ⟨C,e,_,g,_⟩:=dos Z
  rw [e,g.mpr p,z,show peso 2 Z=a by simp [peso,p,r],Nat.add_comm (n+2),
      Nat.pow_add 3 a (n+2),Nat.mul_assoc]

/-- Comparación de los errores. El extremo inferior sólo se puede
    tocar en la banda cero, con el primer bit del visitante par. -/
theorem errores {Y U a n h v : Nat}
    (e : 4*(Y+1)=3^(n+2+a)*v+3) (p : banda h Y (iterar 2 U)) :
    ∃ k, k+peso 2 U=1+a+h ∧
      3^(n+k)*(3*v)≤U+1 ∧ U<3^(n+k)*(3*v)+3^k ∧
      (U+1=3^(n+k)*(3*v) → h=0 ∧ U%2=0) := by
  obtain ⟨M,m,t,q⟩:=p
  obtain ⟨C,f,c,b,l⟩:=dos U
  let A:=3^(n+2+a+h)*v
  have r : 3^peso 2 U*(U+1)+C+4*M=A+3^(h+1)+4 := by
    have s : 4*(iterar 2 U+M)=3^h*(4*(Y+1)) := by rw [q,Nat.mul_left_comm]
    rw [e,Nat.mul_add (3^h),←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm h (n+2+a),
        ←Nat.pow_succ] at s
    unfold A
    omega
  have d : A ≤ 3^peso 2 U*(U+1) ∧
      (3^peso 2 U*(U+1)=A → h=0 ∧ U%2=0) := by
    by_cases y : h=0
    · rw [y,Nat.pow_zero] at t
      rw [y] at r
      have : (3:Nat)^(0+1)=3 := rfl
      omega
    have :=cuatro (by omega : 0<h)
    omega
  have u:=UltimoImpar.tope 2 U
  have w : peso 2 U≤1+h := by
    apply Nat.le_of_not_gt
    intro v0
    have i : h=0 := by omega
    have o : peso 2 U=2 := by omega
    rw [o,l o,i] at r
    rw [i,Nat.pow_zero] at t
    have A0 : 9∣A := by
      unfold A
      rw [show n+2+a+h=2+(n+a+h) by omega,Nat.pow_add,Nat.mul_assoc]
      exact Nat.dvd_mul_right 9 _
    have : (3:Nat)^(0+1)=3 := rfl
    have : (3:Nat)^2=9 := rfl
    omega
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (by omega : peso 2 U≤1+a+h)
  have a0 : 3^peso 2 U*(3^(n+k)*(3*v))=A := by
    unfold A
    rw [←Nat.mul_assoc,←Nat.pow_add,←Nat.mul_assoc,←Nat.pow_succ,
        show (peso 2 U+(n+k)).succ=n+2+a+h by omega]
  have a1:=Nat.pow_pos (n:=peso 2 U) (by decide : 0<3)
  refine ⟨k,by omega,Nat.le_of_mul_le_mul_left (by rw [a0]; exact d.1) a1,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^peso 2 U)
    rw [Nat.mul_add,a0,←Nat.pow_add,←hk]
    have g:=Nat.pow_le_pow_right (by decide : 0<3) (by omega : h+1≤1+a+h)
    rw [Nat.mul_add,Nat.mul_one] at r
    omega
  intro g
  exact d.2 (by rw [g,a0])

#print axioms dos
#print axioms errores
end DosBits
