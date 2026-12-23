import CodexBAlturaPrecio

/- Codex B · En cada entero primo con tres se puede retroceder
   por dos bloques con un impar. Sus costes son como máximo 4 y 6
   pasos del atajo. Los predecesores vuelven a ser primos con tres. -/
namespace CodexBDosEntradas
open Salidas Reinicios
variable {x y a b i z k d : ℕ}

structure Paso (x a y : ℕ) : Prop where
  positivo : 0<a
  antes : 3*y+1=2^a*x
  sigue : y%3≠0

theorem opciones (h : x%3≠0) :
    ∃ a b, 0<a ∧ a≤4 ∧ a<b ∧ b≤6 ∧ a%2=b%2 ∧
      ((2^a*x%9=4 ∧ 2^b*x%9=7) ∨ (2^a*x%9=7 ∧ 2^b*x%9=4)) := by
  rcases show x%9=1 ∨ x%9=2 ∨ x%9=4 ∨ x%9=5 ∨ x%9=7 ∨ x%9=8 by omega with
    u|u|u|u|u|u
  · exact ⟨2,4,by norm_num;omega⟩
  · exact ⟨1,3,by norm_num;omega⟩
  · exact ⟨2,6,by norm_num;omega⟩
  · exact ⟨3,5,by norm_num;omega⟩
  · exact ⟨4,6,by norm_num;omega⟩
  exact ⟨1,5,by norm_num;omega⟩

theorem dos (h : x%3≠0) :
    ∃ a b y z, Paso x a y ∧ Paso x b z ∧ a≤4 ∧ a<b ∧ b≤6 ∧
      a%2=b%2 ∧ y%3≠z%3 := by
  obtain ⟨a,b,g,l,t,f,u,w⟩ := opciones h
  exact ⟨a,b,(2^a*x-1)/3,(2^b*x-1)/3,⟨g,by omega,by omega⟩,
    ⟨by omega,by omega,by omega⟩,l,t,f,u,by omega⟩

theorem Paso.impar (p : Paso x a y) : y%2=1 := by
  have h := p.antes
  have q := p.positivo
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
  rw [pow_succ',mul_assoc] at h
  omega

theorem pares (h : i≤k) : iterar i (2^k*x)≤2^k*x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,mul_assoc,(CodexBPaso.quitar_pares i _).1]
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem Paso.ruta (p : Paso x a y) : iterar a y=x ∧ peso a y=1 ∧
    ∀ i≤a, iterar i y≤2^a*x := by
  have h := p.antes
  have q := p.positivo
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
  rw [pow_succ',mul_assoc] at h
  have u := p.impar
  have e : T y=2^k*x := by rw [T,ite_eq_right (by omega : y%2≠0)];omega
  rw [iterar,peso,e,u,(CodexBPaso.quitar_pares _ _).1,(CodexBPaso.quitar_pares _ _).2]
  refine ⟨rfl,rfl,?_⟩
  intro i l
  rw [pow_succ',mul_assoc]
  cases i with
  | zero => rw [iterar];omega
  | succ i =>
    rw [iterar,e]
    have v := pares (x:=x) (k:=k) (i:=i) (by omega)
    omega

theorem bits (d : ℕ) : 2^d%3=1+d%2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    rcases show d%2=0 ∨ d%2=1 by omega with e|e <;> rw [e] <;> norm_num <;> omega

theorem modulo (h : a%2=b%2) (ry : y%3≠0) (rz : z%3≠0) (u : y%3≠z%3) :
    (2^a*y)%3=2 ∨ (2^b*z)%3=2 := by
  rw [Nat.mul_mod,Nat.mul_mod (2^b),bits,bits,h]
  rcases show (y%3=1 ∧ z%3=2) ∨ (y%3=2 ∧ z%3=1) by omega with
    ⟨i,j⟩ | ⟨i,j⟩ <;> rw [i,j] <;>
    rcases show b%2=0 ∨ b%2=1 by omega with e|e <;> rw [e] <;> decide

end CodexBDosEntradas

#print axioms CodexBDosEntradas.dos
#print axioms CodexBDosEntradas.Paso.ruta
#print axioms CodexBDosEntradas.modulo
