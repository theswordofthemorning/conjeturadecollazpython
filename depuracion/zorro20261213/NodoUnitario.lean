/- Relación de las clases de residuos con los terminales de la lista libre. -/
import FlechaUnitaria
import ClasesUnitarias
namespace NodoUnitario
open Salidas Copa VecinasPrefijo TerminalesHuella FuenteTerminal FlechaUnitaria
open AritmeticaUnitaria ClasesUnitarias

def Nodo (X : Nat) := 1<X-1 ∧ Terminal (X-1)
def Racha (r X : Nat) := ∃ v, X=2^r*v ∧ v%2=1

variable {r X Y : Nat}

theorem datos (p : Nodo X) : X%3≠0 ∧ X%4=0 := by
  obtain ⟨g,u⟩ := p
  obtain ⟨h,_⟩ := ((clase (by omega)).mp u).resolve_left (by omega)
  omega

theorem fin (h : 2≤r) (u : Futuro r [] X) (z : X%3≠0) :
    Nodo X ∧ Racha r X := by
  rw [Futuro,Nat.pow_add,Nat.mul_comm 3 (2^r)] at u
  have d : 2^r ∣ X := by
    apply (dosTres r r).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mod_eq_zero
    have g := congrArg (· % 2^r) u
    simp only [Nat.mod_mul_right_mod,Nat.mul_mod_right] at g
    exact g
  obtain ⟨v,e⟩ := d
  rw [e,Nat.mul_left_comm,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at u
  have o : (3^r*v)%4=3 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) u
  have w : v%2=1 := by
    have k : 3^r%2=1 := by rw [Nat.pow_mod]; simp
    have a : (3^r*v)%2=1 := by omega
    rw [Nat.mul_mod,k] at a
    omega
  have y : X%4=0 := by
    obtain ⟨i,b⟩ := Nat.exists_eq_add_of_le h
    rw [e,b,Nat.pow_add,Nat.mul_assoc]
    omega
  have t : FinImpar (X-1) (3^r*v) := ⟨r,v,by omega,w,rfl⟩
  exact ⟨⟨by omega,(clase (by omega)).mpr (Or.inr ⟨by omega,_,t,o⟩)⟩,v,e,w⟩

theorem marcaFinal (q : Nodo X) (p : Racha r X) : Futuro r [] X := by
  obtain ⟨g,u⟩ := q
  obtain ⟨v,e,w⟩ := p
  obtain ⟨_,F,f,o⟩ := ((clase (by omega)).mp u).resolve_left (by omega)
  have b := unico f (show FinImpar (X-1) (3^r*v) from ⟨r,v,by omega,w,rfl⟩)
  rw [Futuro,Nat.pow_add,e,Nat.mul_left_comm,Nat.mul_comm 3 (2^r),
      Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,← b]
  exact congrArg (fun n => 2^r*n) o

theorem destino (h : 2≤r) (e : E r X Y) : Y%3=2 := by
  obtain ⟨k,w⟩ := Nat.exists_eq_add_of_le (show 1≤r by omega)
  have b : (3^r*X)%3=0 := by rw [w,Nat.pow_add,Nat.mul_assoc]; omega
  unfold E at e
  rw [Nat.pow_succ,Nat.mul_assoc] at e
  have g : (2^r*(2*Y))%3=(2^r*1)%3 := by
    rw [← e,Nat.add_mod,b,Nat.zero_add,Nat.mod_mod,Nat.mul_one]
  have c : Nat.Coprime 3 (2^r) := (show Nat.Coprime 3 2 by decide).pow_right _
  have d := (cancelar (x:=2*Y) (y:=1) (b:=0) c).mp g
  omega

theorem origen (h : 2≤r) (e : E r X Y) (z : X%3≠0) (p : Nodo Y) :
    Unidad (X-1) (Y-1) ∧ Racha r X := by
  have b := (datos p).2
  have m := mayor e
  unfold E at e
  have d : 2^r ∣ X := by
    apply (dosTres r r).dvd_of_dvd_mul_left
    rw [← Nat.dvd_add_left (Nat.dvd_refl (2^r)),e,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  obtain ⟨v,a⟩ := d
  rw [a,Nat.mul_left_comm,Nat.pow_succ,Nat.mul_assoc,← Nat.mul_succ] at e
  have w := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) e
  have f : Futuro r [] X := by
    rw [Futuro,Nat.pow_add,a,Nat.mul_left_comm,Nat.mul_comm 3 (2^r),
        Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact congrArg (fun j => 2^r*j) (show (3^r*v)%4=3 by omega)
  obtain ⟨⟨g,u⟩,l⟩ := fin h f z
  obtain ⟨n,i⟩ := corresponde (by omega) u (by omega)
  have o : v%2=1 := by
    obtain ⟨y,j,k⟩ := l
    have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (a.symm.trans j)
    omega
  have := unico (valor i).1 (show FinImpar (X-1) (3^r*v) from ⟨r,v,by omega,o,rfl⟩)
  exact ⟨⟨n,i,by omega,p.2⟩,l⟩

theorem ecuacion (g : 0<X) (u : Unidad (X-1) (Y-1)) (p : Racha r X) :
    E r X Y := by
  obtain ⟨n,i,b,_⟩ := u
  obtain ⟨v,a,o⟩ := p
  have := unico (valor i).1 (show FinImpar (X-1) (3^r*v) from ⟨r,v,by omega,o,rfl⟩)
  unfold E
  rw [a,Nat.mul_left_comm,← Nat.mul_succ,Nat.pow_succ,Nat.mul_assoc]
  exact congrArg (fun k => 2^r*k) (by omega)

end NodoUnitario
#print axioms NodoUnitario.fin
#print axioms NodoUnitario.marcaFinal
#print axioms NodoUnitario.destino
#print axioms NodoUnitario.origen
#print axioms NodoUnitario.ecuacion
