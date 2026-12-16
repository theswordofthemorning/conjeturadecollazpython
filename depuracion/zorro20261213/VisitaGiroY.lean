/- Si se conserva una visita a tiempo, no se necesita la transición
   del lado derecho intermedio. -/
import RecorteGiroY
namespace VisitaGiroY
open Salidas VecinasPrefijo TerminalesHuella GiroY FechaGiroY SustituirY
open RedGiroY RecorteGiroY RedHuellas

variable {L H n m x y e c a b i p j : Nat} {D : Nat → Prop}

def Conserva (L : Nat) (D : Nat → Prop) (x : Nat) :=
  (∃ l, l<L ∧ x=9*l+2) ∨ (∃ l, l<L ∧ ¬D l ∧ x=81*l+20)

theorem unica (u : Giro e c n m) (v : Giro a b n p) : e=a ∧ c=b ∧ m=p := by
  have z := RetornoElegido.univoco (GiroY.fecha u) (GiroY.fecha v)
  have g := (InicioArcoY.inicial u (fuente u).1).mp (RedGiroY.origen v)
  have r := u.1
  have s := v.1
  unfold marca izquierda at g
  split at g <;> split at g <;> omega

theorem camino (k : Conserva L D x) (h : Hojas H x y) : Recorte L H D x y := by
  rcases k with ⟨l,q,rfl⟩|⟨l,q,z,rfl⟩
  · exact .izquierda q h
  exact .completa q z h

theorem visita (g : Giro e c n m) (k : m<L) (r : Conserva L D x)
    (v : iterar j x=81*n+20) (h : j+(e+3)≤H) :
    Recorte L H D (marca c n) (81*m+20) := by
  obtain ⟨s,⟨i,u,f⟩,p⟩ := FechaGiroY.puente g (Nat.le_refl _)
  have y : Hojas H x (marca c n) := ⟨j,by omega,by rw [v];exact RedGiroY.origen g⟩
  have z : Hojas H x s := ⟨j+i,by omega,by rw [sumar,v];exact f⟩
  exact .unir (.vuelta (camino r y)) (.unir (camino r z) (.vuelta (.inicial k p)))

theorem recortar (p : ∀ n, D n → n<L → ∃ e c m, Giro e c n m ∧ m<L ∧
    ∃ x j, Conserva L D x ∧ iterar j x=81*n+20 ∧ j+(e+3)≤H) :
    ∀ x y, Red L H x y ↔ Recorte L H D x y := by
  have z : ∀ n, D n → n<L → Corta L H n := by
    intro n u k
    obtain ⟨e,c,m,g,t,_⟩ := p n u k
    exact ⟨e,c,m,g,Or.inr (Or.inr t)⟩
  apply (criterio z).mpr
  intro n e c m u k g _ _ t
  obtain ⟨a,b,l,r,_,x,j,w,d,o⟩ := p n u k
  have := (unica g r).1
  exact visita g t w d (by omega)

theorem intermedios (h : 20≤H)
    (p : ∀ n, D n → n<L → ∃ k m a b e c, k<L ∧ ¬D k ∧ m<L ∧
      ArcoY.Arco a b k n ∧ ArcoY.Arco e c n m) :
    ∀ x y, Red L H x y ↔ Recorte L H D x y := by
  apply recortar
  intro n u r
  obtain ⟨k,m,a,b,e,c,w,z,t,f,g⟩ := p n u r
  refine ⟨e,c,m,g.2,t,81*k+20,a+6+b,Or.inr ⟨k,w,z,rfl⟩,?_,?_⟩
  · have q := (ArcoY.fecha f).2.1
    rw [show 9*(9*k+2)+2=81*k+20 by omega] at q
    omega
  have := f.1
  have := f.2.1
  have := g.1
  omega

end VisitaGiroY
#print axioms VisitaGiroY.unica
#print axioms VisitaGiroY.visita
#print axioms VisitaGiroY.recortar
#print axioms VisitaGiroY.intermedios
