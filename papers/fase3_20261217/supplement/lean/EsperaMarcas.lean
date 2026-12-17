/- Cada marca exterior distinta conserva su identidad hasta el
   primer evento. El coste interior se reparte entre todas. -/
import TramosDisjuntos
namespace EsperaMarcas
open Salidas PrimeraMarca TiempoTecho TramosDisjuntos CapasPrefijos
variable {M x y a b k n h q i j v : Nat}

def Fecha (M x a v : Nat) :=
  Evento M (iterar v x) a ∧ ∀ j, j<v → Limpio M (iterar j x)

theorem queda (p : Fecha M x a v) (u : i≤v) : Primera M (iterar i x) a := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le u
  exact ⟨l,by rw [← sumar]; exact p.1,fun j b => by rw [← sumar]; exact p.2 _ (by omega)⟩

theorem distintas (p : Fecha M x a v) (u : i<j) (t : j<v) :
    iterar i x≠iterar j x := by
  have r : Antes x (iterar v x) v := by
    intro m s e
    have d := p.2 m s
    rw [e] at d
    exact d a p.1
  intro e
  exact sinVuelta (show iterar v x=iterar v x from rfl) r u t e

theorem demora (g : 9*(M+1)≤2*2^h) (w : 3^q≤2^h)
    (f A V : Nat → Nat)
    (p : ∀ a, a<k → 0<f a ∧ f a≤M ∧ Fecha M (f a) (A a) (V a) ∧ n+h≤V a)
    (d : ∀ a b, a<k → b<k → A a=A b → a=b) :
    k*n≤bosque q h 0+k*borde h := by
  by_cases e : n=0
  · simp [e]
  have u (a i : Nat) (t : a<k) (b : i<n) : iterar i (f a)<2^h := by
    obtain ⟨_,y,r,v⟩ := p a t
    exact PlazoMarca.localGeneral (L:=n-1) y g (fun j l => r.2 j (by omega)) i (by omega)
  apply sumarTodo (fun a t => (p a t).1) (fun a t => u a 0 t (by omega)) u _ w
  intro a b i j t s r l m
  obtain ⟨_,_,y,z⟩ := p a t
  obtain ⟨_,_,Y,Z⟩ := p b s
  have e := queda (i:=i) y (by omega)
  rw [m] at e
  have o := d _ _ t s (DetectorTecho.unicoEvento e (queda Y (by omega)))
  subst b
  rcases Nat.lt_trichotomy i j with v|v|v
  · exact False.elim (distintas y v (by omega) m)
  · exact ⟨rfl,v⟩
  exact False.elim (distintas y v (by omega) m.symm)

end EsperaMarcas
#print axioms EsperaMarcas.queda
#print axioms EsperaMarcas.distintas
#print axioms EsperaMarcas.demora
