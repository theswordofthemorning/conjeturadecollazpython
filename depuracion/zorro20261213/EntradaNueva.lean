/- Toda derecha de índice 5 módulo 8 del último cuarto aporta
   un terminal nuevo sin flechas entrantes a plazo cero. -/
import CosteEncuentro
namespace EntradaNueva
open Salidas VecinasPrefijo TerminalesHuella RedHuellas RaicesGrafo
open IndiceTerminal FuenteTerminal ComponenteTerminal
variable {k L i a b s n : Nat} {e : Nat → Nat}

theorem fuente (p : k%8=5) : Fuente ((27*k+1)/8) (54*k+13) := by
  let l := 9*k+2
  obtain ⟨t,_,_,g,h⟩ := (dominio l).mpr (by unfold l Clases; omega)
  have tt : t=54*k+13 := by
    rcases h with rfl|rfl
    · obtain ⟨F,f,_⟩ := VecinasPrefijo.existe (3*l)
      have := (primero f (by unfold l; omega)).mp g
      unfold l at *
      omega
    unfold l
    omega
  rw [tt] at g
  unfold Fuente
  rw [show 16*((27*k+1)/8)+11=54*k+13 by omega]
  exact ⟨mismo _,g⟩

theorem activa (p : k%8=5) (g : k<L) (e : Nat → Nat) :
    Flecha L 0 e (54*k+13) (e ((3*(81*k+20)+1)/4)) := by
  refine ⟨_,?_,fuente p,by rw [show 18*((27*k+1)/8)+13=(3*(81*k+20)+1)/4 by omega]⟩
  rw [show 24*((27*k+1)/8)+17=81*k+20 by omega]
  exact ⟨_,0,⟨k,g,.inr rfl⟩,by decide,mismo _⟩

theorem limite (h : 0<a) (q : Camino a i b) : b≤a := by
  induction q with
  | fin => omega
  | paso r _ ih =>
    obtain ⟨u,v,_⟩ := menor h r
    have := ih u
    omega

theorem ladoAnterior (p : Usado L 0 b) :
    ∃ a i, 0<a ∧ a<81*L ∧ a%9=2 ∧ Camino a i b := by
  obtain ⟨a,i,⟨l,h,g⟩,u,j,q⟩ := p
  rw [show i=0 by omega] at q
  refine ⟨a,j,positivoLado g,?_,?_,q⟩ <;> rcases g with g|g <;> omega

theorem nuevo (u : 3*L≤4*k) : ¬Usado (L/2) 0 (54*k+13) := by
  intro p
  obtain ⟨_,_,h,g,_,q⟩ := ladoAnterior p
  have := limite h q
  omega

theorem inaccesible (u : 3*L≤4*k) : ¬Usado L 0 (72*k+17) := by
  intro p
  obtain ⟨a,i,h,g,z,q⟩ := ladoAnterior p
  generalize eq : 72*k+17=b at q
  cases q with
  | fin => omega
  | paso r q =>
    obtain ⟨f,l,_⟩ := menor h r
    cases q with
    | fin => unfold Baja at r; omega
    | paso w t =>
      obtain ⟨v,_,j⟩ := menor f w
      have := limite v t
      have := (menor h r).2.2
      omega

theorem sinEntrada (f : Selector e) (u : 3*L≤4*k) (s : Nat) :
    ¬ Flecha L 0 e s (54*k+13) := by
  rintro ⟨n,p,_,g⟩
  obtain ⟨a,i,h,m,_,r⟩ := ladoAnterior p
  have z := limite h r
  obtain ⟨⟨j,q⟩,_⟩ := f (18*n+13) (by omega)
  rw [g] at q
  generalize eq : 54*k+13=b at q
  generalize ed : 18*n+13=d at q
  cases q with
  | fin =>
    rw [show 24*n+17=72*k+17 by omega] at p
    exact inaccesible u p
  | paso v w =>
    obtain ⟨l,_,x⟩ := menor (by omega) v
    cases w with
    | fin => unfold Baja at v; omega
    | paso o t =>
      obtain ⟨y,_,b⟩ := menor l o
      have := limite y t
      omega

end EntradaNueva
#print axioms EntradaNueva.activa
#print axioms EntradaNueva.nuevo
#print axioms EntradaNueva.sinEntrada
