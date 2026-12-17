/- Un récord estricto del multiplicador después de la segunda
   entrada tiene dos impares inmediatamente anteriores. -/
import FibraEvento
namespace RecordGanancia
open Salidas PalabrasExcursion PrimeraMarca EsperaMarcas
variable {x i h j S : Nat}

def Record (x i : Nat) :=
  ∀ j, j<i → 3^(cuenta j x)*2^i < 3^(cuenta i x)*2^j

def Exito (x i : Nat) := Record x i ∧ 2≤i ∧ iterar i x%4=2

theorem cola (p : Record x i) (e : j+h=i) (b : j<i) :
    2^h<3^cuenta h (iterar j x) := by
  have d := p j b
  rw [← e,ContraccionParidades.suma,Nat.pow_add,Nat.pow_add,
    Nat.mul_right_comm (3^cuenta j x) (3^_)] at d
  rw [← Nat.mul_assoc] at d
  exact Nat.lt_of_mul_lt_mul_left d

theorem mayor (p : Record x i) (g : 0<x) (u : j<i) : iterar j x<iterar i x := by
  obtain ⟨h,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt u)
  have a := Nat.mul_lt_mul_of_pos_right (cola p e.symm u) (TerminalesHuella.positivo g j)
  have t := Nat.lt_of_lt_of_le a (CapasPrefijos.multiplicador h (iterar j x))
  rw [← sumar,← e] at t
  exact Nat.lt_of_mul_lt_mul_left t

theorem dos (a : Nat) (p : 2^2<3^cuenta 2 a) : T (T a)%9=8 := by
  have w : cuenta 2 a=2 := by
    have b : cuenta 2 a≤2 := by simp [cuenta]; omega
    apply Nat.le_antisymm b
    apply Nat.le_of_not_lt
    intro g
    have := Nat.pow_le_pow_right (by decide : 0<3) (show cuenta 2 a≤1 by omega)
    omega
  simp only [cuenta] at w
  have u : a%2≠0 := by omega
  have v : T a%2≠0 := by omega
  have a₁ : 2*T a=3*a+1 := by rw [T,if_neg u]; omega
  have a₂ : 2*T (T a)=3*T a+1 := by rw [T,if_neg v]; omega
  have a₃ : a%4=3 := by omega
  have a₄ : T (T a)=9*(a/4)+8 := by omega
  omega

theorem forma (p : Exito x i) : ∃ n, iterar i x=36*n+26 := by
  obtain ⟨r,g,o⟩ := p
  obtain ⟨j,e⟩ : ∃ j, j+2=i := ⟨i-2,by omega⟩
  have a := dos _ (cola r e (by omega))
  change iterar 2 (iterar j x)%9=8 at a
  rw [← sumar,e] at a
  exact ⟨iterar i x/36,by omega⟩

theorem precio (p : Exito x i) (g : 0<x) (b : 3*2^i≤3^cuenta i x) :
    ∃ n, iterar i x=36*n+26 ∧ x<24*n+17 ∧ Fecha (24*n+16) x n i := by
  obtain ⟨n,e⟩ := forma p
  have u := Nat.le_trans (Nat.mul_le_mul_right x b) (CapasPrefijos.multiplicador i x)
  rw [Nat.mul_comm 3,Nat.mul_assoc] at u
  have : 3*x≤iterar i x := Nat.le_of_mul_le_mul_left u (Nat.pow_pos (by decide : 0<2))
  refine ⟨n,e,by omega,formas.mpr ⟨by omega,Or.inl e⟩,?_⟩
  intro j v m w
  have := mayor p.1 g v
  have := formas.mp w
  omega

theorem techo (v : i≤h) (b : x<2^h) (a : 3^cuenta i x*(2*2^h)<S*2^i) :
    iterar i x<S := by
  have z := Nat.pow_le_pow_right (by decide : 0<2) v
  have t := Nat.lt_of_lt_of_le (RetornoExcursion.final i x) (Nat.mul_le_mul_left _
    (show x+2^i≤2*2^h by omega))
  rw [Nat.mul_comm S] at a
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_trans t a)

end RecordGanancia
#print axioms RecordGanancia.cola
#print axioms RecordGanancia.mayor
#print axioms RecordGanancia.forma
#print axioms RecordGanancia.precio
#print axioms RecordGanancia.techo
