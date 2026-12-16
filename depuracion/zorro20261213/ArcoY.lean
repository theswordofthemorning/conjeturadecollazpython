/- La ventana de fechas y la ecuación de un enlace interno. -/
import InternoY
namespace ArcoY
open AntecedentesY ApoyoOmitido FibraRegreso TechoFuente
open TramoGeneral RegresoTotal RetornoElegido

def Arco (e c n m : Nat) :=
  e≤5 ∧ c≤1 ∧ ∃ v, Valor m e v ∧ 27*n+8=2^(e+4+c)*v

variable {m n w e c v h H : Nat}

theorem interno (a : Perdido w m (2^(h+1)) H) (b : maximo h≤H)
    (p : Anterior (9*m+2) n) (x : n<w/2) :
    ∃ e c, Arco e c n m ∧ (c=0 ∧ w≤9*n+2 ∨ c=1 ∧ 4*w≤9*n) := by
  obtain ⟨e,v,g,_⟩ := CuentaRegreso.todos m
  have t : e≤5 := by
    by_cases f : e≤5
    · exact f
    have y := AntecedenteOmitido.limite a b
    have z := g.1
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤e)
    rw [Nat.pow_add,Nat.mul_assoc] at z
    omega
  rcases InternoY.ramas a b g p x with ⟨s,d⟩|⟨s,d⟩
  · refine ⟨e,0,⟨t,by decide,v,g,?_⟩,Or.inl ⟨rfl,d⟩⟩
    rw [show e+4+0=2+(e+2) by omega,Nat.pow_add,Nat.mul_assoc]
    exact s
  refine ⟨e,1,⟨t,by decide,v,g,?_⟩,Or.inr ⟨rfl,d⟩⟩
  rw [show e+4+1=3+(e+2) by omega,Nat.pow_add,Nat.mul_assoc]
  exact s

theorem fecha (g : Arco e c n m) : Primero (9*n+2) (9*m+2) (e+6+c) := by
  obtain ⟨_,p,v,⟨s,_⟩,d⟩ := g
  have o : v%2=1 := by
    rw [Nat.mul_comm] at s
    have := congrArg (·%2) s
    rw [Nat.mul_mod,Nat.pow_mod] at this
    simp at this
    omega
  rw [show e+4+c=2+(e+2+c) by omega,Nat.pow_add,Nat.mul_assoc] at d
  let a := (81*n+20)/4
  have t : Inicio (9*n+2) a 1 := by
    unfold Inicio a
    omega
  have r : Bloque a (9*m+2) (e+2+c) (1-c) := by
    refine ⟨t.2.1,by omega,3*v,?_,by omega,?_⟩
    · rw [Nat.mul_left_comm]
      unfold a
      omega
    rw [show e+2+c+(1-c)=3+e by omega,Nat.pow_add,
      Nat.mul_assoc,
      Nat.mul_left_comm (3^e),s.symm]
    omega
  rw [show e+6+c=2*1+(e+2+c+2) by omega]
  exact RegresoTotal.fecha t r

theorem ecuacion (g : Arco e c n m) :
    2^(e+6+c)*m+2^(e+4+c)=3^(e+3)*n+8*3^e := by
  obtain ⟨_,_,v,⟨s,_⟩,d⟩ := g
  have p := congrArg (3^e * ·) d
  rw [Nat.mul_left_comm (3^e) (2^(e+4+c)),← s,Nat.mul_add,Nat.mul_add,
      Nat.mul_left_comm,Nat.mul_left_comm (2^(e+4+c))] at p
  rw [show e+6+c=2+(e+4+c) by omega,Nat.pow_add,Nat.pow_add 3,
      Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm (3^e),Nat.mul_comm 8]
  omega

end ArcoY
#print axioms ArcoY.interno
#print axioms ArcoY.fecha
#print axioms ArcoY.ecuacion
