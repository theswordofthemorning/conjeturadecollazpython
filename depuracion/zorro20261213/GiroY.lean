/- Regreso de la rama p=1 sin acotar la valoración ni el plazo. -/
import ArcoY
namespace GiroY
open FibraRegreso AntecedentesY RegresoTotal RetornoElegido TramoGeneral

def Giro (e c n m : Nat) :=
  c≤1 ∧ ∃ v, Valor m e v ∧ 27*n+8=2^(e+4+c)*v

variable {e c n m v : Nat}

theorem ampliar (g : ArcoY.Arco e c n m) : Giro e c n m := g.2

theorem ocho (g : Giro e c n m) : n%16=8 := by
  obtain ⟨_,v,_,s⟩ := g
  rw [show e+4+c=4+(e+c) by omega,Nat.pow_add,Nat.mul_assoc] at s
  omega

theorem reconocer (p : Anterior (9*m+2) n) (u : n%16=8) :
    ∃ e c, Giro e c n m := by
  obtain ⟨e,v,g,_⟩ := CuentaRegreso.todos m
  have r := necesaria (UnicoApoyoY.derecho g) p
  unfold Familias at r
  rw [show e+2=2+e by omega,Nat.pow_add,Nat.mul_assoc] at r
  rcases (show 27*n+8=16*(2^e*v) ∨ 27*n+8=32*(2^e*v) by omega) with k|k
  · refine ⟨e,0,by decide,v,g,?_⟩
    rw [show e+4+0=4+e by omega,Nat.pow_add,Nat.mul_assoc]
    exact k
  refine ⟨e,1,by decide,v,g,?_⟩
  rw [show e+4+1=5+e by omega,Nat.pow_add,Nat.mul_assoc]
  exact k

theorem impar (p : Valor m e v) : v%2=1 := by
  have y := congrArg (·%2) p.1
  rw [Nat.mul_mod,Nat.pow_mod] at y
  simp at y
  omega

theorem fecha (g : Giro e c n m) : Primero (9*n+2) (9*m+2) (e+6+c) := by
  have h := ocho g
  obtain ⟨k,v,u,t⟩ := g
  let a := (81*n+20)/4
  have z : Inicio (9*n+2) a 1 := by unfold a Inicio;omega
  have f : Bloque a (9*m+2) (e+2+c) (1-c) := by
    have o := impar u
    refine ⟨z.2.1,by omega,3*v,?_,by omega,?_⟩
    · rw [show e+4+c=2+(e+2+c) by omega,Nat.pow_add,Nat.mul_assoc] at t
      rw [Nat.mul_left_comm]
      unfold a
      omega
    rw [show e+2+c+(1-c)=3+e by omega,Nat.pow_add,Nat.mul_assoc,
        Nat.mul_left_comm (3^e),← u.1]
    omega
  exact (show e+6+c=2*1+(e+2+c+2) by omega).symm ▸ RegresoTotal.fecha z f

theorem caracterizacion :
    (∃ e c, Giro e c n m) ↔ n%16=8 ∧ Anterior (9*m+2) n := by
  constructor
  · rintro ⟨e,c,g⟩
    exact ⟨ocho g,_,fecha g⟩
  exact fun ⟨h,p⟩ => reconocer p h

end GiroY
#print axioms GiroY.ampliar
#print axioms GiroY.fecha
#print axioms GiroY.caracterizacion
