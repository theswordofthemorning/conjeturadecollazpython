/- Un índice menor puede aportar la hoja compartida desde su propio
   prefijo aun cuando el mayor tarde en encontrar un código inferior. -/
import FechaElegida
namespace AtajoDerecho
open Salidas VecinasPrefijo TerminalesHuella InduccionImpares PrimerCodigo
open FechasTerminales RedHuellas

def Enlace (p a q : Nat) := ∃ u, 4*p+1=3^a*u ∧ 27*q+7=2^(a+2)*u
variable {p a q H L : Nat}

theorem menor (v : Enlace p a q) : q<p ∧ Elegido (2*q+1) := by
  obtain ⟨u,e,f⟩ := v
  have c := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 2≤3) a)
  rw [Nat.pow_add, Nat.mul_right_comm, Nat.mul_comm _ 4] at f
  unfold Elegido
  dsimp
  omega

theorem fecha (v : Enlace p a q) : iterar (a+1) (81*q+20)=72*p+17 := by
  obtain ⟨u,e,f⟩ := v
  have c : 81*q+20+1=2^(a+1)*(6*u) := by
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm] at f
    rw [Nat.mul_left_comm]
    omega
  have w := Triangulo.racha _ _ _ c
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^a) 6] at w
  omega

theorem comun (v : Enlace p a q) : ∃ s, Hoja (81*p+20) s ∧
    Hoja (iterar (a+1) (81*q+20)) s := by
  obtain ⟨s,h⟩ := hay (show 0<54*p+13 by omega)
  rw [fecha v]
  exact ⟨s,FechasTerminales.paso (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))) h,
    FechasTerminales.paso (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)) h⟩

theorem atajo (v : Enlace p a q) (l : p<L) (r : a+1≤H) :
    Menor (2*p+1) L H := by
  obtain ⟨c,d⟩ := menor v
  obtain ⟨s,b,h⟩ := comun v
  refine ⟨2*q+1,by omega,d,?_⟩
  rw [EntrarBloques.origenDerecho,EntrarBloques.origenDerecho]
  exact .unir (.hoja l (Or.inr (by omega)) ⟨0,by omega,by
    rw [show 9*(9*p+2)+2=81*p+20 by omega]; exact b⟩)
    (.vuelta (.hoja (l:=q) (by omega) (Or.inr (by omega)) ⟨a+1,r,by
      rw [show 9*(9*q+2)+2=81*q+20 by omega]; exact h⟩))

theorem uno : Enlace p 0 q ↔ 16*p=27*q+3 := by
  constructor
  · rintro ⟨u,h,f⟩
    omega
  exact fun h => ⟨4*p+1,by omega,by omega⟩

theorem doce (v : p%27=12) (l : p<L) (r : 1≤H) : Menor (2*p+1) L H :=
  atajo (q:=(16*p-3)/27) (a:=0) (uno.mpr (by omega)) l r

end AtajoDerecho
#print axioms AtajoDerecho.menor
#print axioms AtajoDerecho.fecha
#print axioms AtajoDerecho.comun
#print axioms AtajoDerecho.atajo
#print axioms AtajoDerecho.doce
