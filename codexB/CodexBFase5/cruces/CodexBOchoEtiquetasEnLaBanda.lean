import CodexBUnidadConEtiqueta

/- Codex B · R292. Guardar la clase completa al llevar cada
   natural a un representante impar y coprimo con tres. La
   etiqueta y ese representante recuperan la entrada. -/
namespace CodexBOchoEtiquetasEnLaBanda
open Salidas (T iterar)
open CodexBUnidadConEtiqueta (Cambia clase existe unico potencia)
open CodexBCopiasEnProgresion (quita)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z a b i j t : ℕ}
set_option maxHeartbeats 1500000

def Impar (a : ℕ) := a%2=1 ∧ a%3≠0
def Guarda (x a t : ℕ) :=
  Impar a ∧ ∃ z b i, Cambia x z b ∧ i<4 ∧ 3*a+1=2^(i+1)*z ∧ t=4*b+i

theorem marca (g : z%3≠0) :
    ∃ a i, Impar a ∧ i<4 ∧ 3*a+1=2^(i+1)*z ∧ 3*a≤16*z := by
  rcases (show z%9=1 ∨ z%9=2 ∨ z%9=4 ∨ z%9=5 ∨ z%9=7 ∨ z%9=8 by omega)
    with h|h|h|h|h|h
  · exact ⟨(4*z-1)/3,1,by unfold Impar;omega,by decide,by norm_num;omega,by omega⟩
  · exact ⟨(2*z-1)/3,0,by unfold Impar;omega,by decide,by norm_num;omega,by omega⟩
  · exact ⟨(4*z-1)/3,1,by unfold Impar;omega,by decide,by norm_num;omega,by omega⟩
  · exact ⟨(8*z-1)/3,2,by unfold Impar;omega,by decide,by norm_num;omega,by omega⟩
  · exact ⟨(16*z-1)/3,3,by unfold Impar;omega,by decide,by norm_num;omega,by omega⟩
  · exact ⟨(2*z-1)/3,0,by unfold Impar;omega,by decide,by norm_num;omega,by omega⟩

theorem guarda (p : 0<x) : ∃ a t, Guarda x a t ∧ t<8 ∧ a≤27*x := by
  obtain ⟨z,b,g,u,e,v⟩ := existe p
  obtain ⟨a,i,l,r,h,w⟩ := marca e
  exact ⟨a,4*b+i,⟨l,z,b,i,g,r,h,rfl⟩,by omega,by omega⟩

theorem conserva (g : Guarda x a t) : Identicos x a := by
  obtain ⟨l,z,b,i,p,_,h,_⟩ := g
  refine identicos_trans (clase p) (identicos_symm ((CodexBIdentidad.shortcut ..).mpr ?_))
  have v : T a=2^i*z := by
    rw [pow_succ',mul_assoc] at h
    have := l.1
    unfold T
    split <;> omega
  exact ⟨i+1,0,by rw [iterar,iterar,v,quita]⟩

theorem recupera (g : Guarda x a t) (f : Guarda y a t) : x=y := by
  obtain ⟨_,u,b,i,p,l,h,e⟩ := g
  obtain ⟨_,v,c,j,q,r,m,d⟩ := f
  have k : 4*b=4*c := by omega
  rw [show i=j by omega,m] at h
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(j+1)) h
  rw [show c=b by omega,this] at q
  exact unico p q

theorem sin_perdida (g : Guarda x a t) (f : Guarda y b t) (h : 2^i*a=2^j*b) : x=y := by
  have t := (potencia g.1.1 f.1.1 h).2
  subst b
  exact recupera g f

end CodexBOchoEtiquetasEnLaBanda
#print axioms CodexBOchoEtiquetasEnLaBanda.marca
#print axioms CodexBOchoEtiquetasEnLaBanda.guarda
#print axioms CodexBOchoEtiquetasEnLaBanda.conserva
#print axioms CodexBOchoEtiquetasEnLaBanda.recupera
#print axioms CodexBOchoEtiquetasEnLaBanda.sin_perdida

