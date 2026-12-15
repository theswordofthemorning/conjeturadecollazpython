/- Tritonas. Una mejora proporcional en la pareja de una potencia
   de dos se prolongaría a una progresión infinita de exponentes. -/
import ColaPotencias
namespace TresMarcas.Ultimo.Potencias
open Salidas Reinicios

def Proporcional (k z j D : Nat) :=
  0<z ∧ 3 ∣ z+1 ∧ (j<2*k+1 ∨ (j=2*k+1 ∧ z<2^(2*k+1))) ∧
  ((iterar j z=1 ∧ iterar j (3*z+2)=1+3^(k+1) ∧
    Reinicios.peso j z=D ∧ Reinicios.peso j (3*z+2)+1=D+(k+1)) ∨
   (iterar j (3*z+2)=1 ∧ iterar j z=1+3^(k+1) ∧
    Reinicios.peso j (3*z+2)+1=D ∧ Reinicios.peso j z=D+(k+1)))

theorem implica {k z j D : Nat} (p : Proporcional k z j D) :
    Mejora (2*k+1) (2^(2*k+1)) := by
  obtain ⟨a,b,c,e⟩ := p
  refine ⟨z,j,a,b,c,?_⟩
  unfold Coincide
  rw [potencia,pareja]
  rcases e with ⟨f,g,_⟩|⟨f,g,_⟩
  · exact Or.inl ⟨f.symm,g.symm⟩
  exact Or.inr ⟨f.symm,g.symm⟩

theorem periodo (D n : Nat) : ∃ b, 4^(3^D*n)=1+3^D*(3*b) := by
  induction D with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    induction n with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      obtain ⟨t,e⟩ := ih
      exact ⟨1+4*t,by rw [Nat.pow_succ,e]; omega⟩
  | succ D ih =>
    obtain ⟨t,e⟩ := ih
    refine ⟨t*(1+3*(3^D*t)+3*(3^D*t)^2),?_⟩
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_comm 3 (3^D*n),Nat.pow_mul,e]
    grind

theorem sumaPeso (i j x : Nat) :
    Reinicios.peso (i+j) x=Reinicios.peso i x+Reinicios.peso j (iterar i x) := by
  induction i generalizing x with
  | zero => simp [Reinicios.peso,iterar]
  | succ i ih =>
    rw [show i+1+j=i+j+1 by omega,Reinicios.peso,ih]
    exact (Nat.add_assoc _ _ _).symm

theorem finalPar (s : Nat) :
    iterar (2*s) (4^s)=1 ∧ Reinicios.peso (2*s) (4^s)=0 := by
  have a (i : Nat) : Reinicios.peso i (2^i)=0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.pow_succ',Reinicios.peso,Salidas.paso (2^i) (Or.inl rfl),ih]
      omega
  rw [show (4:Nat)^s=2^(2*s) by rw [Nat.pow_mul]]
  exact ⟨potencia _,a _⟩

theorem finalImpar (s k : Nat) :
    iterar (2*s) (1+3^(k+1)*4^s)=1+3^(k+s+1) ∧
    Reinicios.peso (2*s) (1+3^(k+1)*4^s)=s := by
  have h := unoDos (2*s)
  have e := alzar (2*s) 1 (3^(k+1))
  rw [show iterar (2*s) 1=1 by omega, show Reinicios.peso (2*s) 1=s by omega,
      ←Nat.pow_add,show s+(k+1)=k+s+1 by omega,Nat.pow_mul 2, Nat.mul_comm ((2^2)^s)] at e
  exact e

theorem alza {j u a D s t : Nat} (e : 4^s=1+3^D*t) (h : iterar j u=1)
    (p : Reinicios.peso j u+a=D) :
    iterar (j+2*s) (u+2^j*(3^a*t))=1 ∧
    Reinicios.peso (j+2*s) (u+2^j*(3^a*t))+a=D := by
  have b := alzar j u (3^a*t)
  rw [h,←Nat.mul_assoc (3^_),←Nat.pow_add,p,←e] at b
  rw [sumar,sumaPeso,b.1,b.2,(finalPar s).1,(finalPar s).2,Nat.add_zero]
  exact ⟨rfl,p⟩

theorem alzaOtro {j u a D s t k : Nat} (e : 4^s=1+3^D*t)
    (h : iterar j u=1+3^(k+1)) (p : Reinicios.peso j u+a=D+(k+1)) :
    iterar (j+2*s) (u+2^j*(3^a*t))=1+3^(k+s+1) ∧
    Reinicios.peso (j+2*s) (u+2^j*(3^a*t))+a=D+(k+s+1) := by
  have b := alzar j u (3^a*t)
  rw [h,←Nat.mul_assoc (3^_),←Nat.pow_add,p,Nat.add_comm D (k+1),Nat.pow_add 3 (k+1) D] at b
  have g : 1+3^(k+1)+3^(k+1)*3^D*t=1+3^(k+1)*4^s := by
    rw [e,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.add_assoc]
  rw [g] at b
  rw [sumar,sumaPeso,b.1,b.2,(finalImpar s k).1,(finalImpar s k).2]
  exact ⟨rfl,by omega⟩

theorem serie {k z j D : Nat} (p : Proporcional k z j D) {s b : Nat}
    (e : 4^s=1+3^D*(3*b)) :
    Proporcional (k+s) (z+2^j*(3*b)) (j+2*s) D := by
  obtain ⟨hz,dv,lt,f⟩ := p
  refine ⟨by omega,?_,?_,?_⟩
  · rw [Nat.mul_left_comm]; omega
  · rcases lt with l|⟨l,g⟩
    · exact Or.inl (by omega)
    right
    refine ⟨by omega,?_⟩
    have u : 3*b≤3^D*(3*b) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have v := Nat.mul_le_mul_left (2^j) u
    rw [show 2*(k+s)+1=j+2*s by omega,Nat.pow_add,Nat.pow_mul 2,
      show (2:Nat)^2=4 by decide,e,Nat.mul_add,Nat.mul_one]
    rw [←l] at g
    omega
  have g : 3*(z+2^j*(3*b))+2=3*z+2+2^j*(3^1*(3*b)) := by grind
  rw [g]
  rcases f with ⟨a,c,u,v⟩|⟨a,c,u,v⟩
  · have l := alza (a:=0) e a (by simpa using u)
    have r := alzaOtro (a:=1) e c v
    simp only [Nat.pow_zero,Nat.one_mul,Nat.add_zero] at l
    exact Or.inl ⟨l.1,r.1,l.2,r.2⟩
  have l := alza (a:=1) e a u
  have r := alzaOtro (a:=0) e c (by simpa using v)
  simp only [Nat.pow_zero,Nat.one_mul,Nat.add_zero] at r
  exact Or.inr ⟨l.1,r.1,l.2,r.2⟩

theorem progresion {k z j D : Nat} (p : Proporcional k z j D) (n : Nat) :
    ∃ y, Proporcional (k+3^D*n) y (j+2*(3^D*n)) D := by
  obtain ⟨b,e⟩ := periodo D n
  exact ⟨_,serie p e⟩

theorem infinitas {k z j D : Nat} (p : Proporcional k z j D) (n : Nat) :
    Mejora (2*(k+3^D*n)+1) (2^(2*(k+3^D*n)+1)) := by
  obtain ⟨_,e⟩ := progresion p n
  exact implica e

#print axioms periodo
#print axioms serie
#print axioms progresion
#print axioms infinitas
end TresMarcas.Ultimo.Potencias
