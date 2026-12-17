/- Al subir el techo en una unidad sólo puede fusionarse
   la componente de la marca que deja de ser exterior. -/
import TodoDoble
namespace SaltoMinimo
open Salidas TechoTerminal PrimeraMarca MinimosTecho ConexionMarca
open DetectorTecho NacimientoTecho ProyeccionTecho FuenteTerminal PersistenciaTecho
variable {M x y n a s : Nat}

def Pierde (M x : Nat) := Minimo M x ∧ ∃ y, Red (M+1) x y ∧ y<x

theorem indice (p : Pierde M x) : ∃ n, M=24*n+16 ∧ ¬Cierre n := by
  obtain ⟨m,y,r,b⟩ := p
  have h : ¬Interna M := by
    intro t
    exact Nat.not_le.mpr b (m.2.2 _ (conservar t r m.2.1 (by have := m.2.1; omega)))
  apply Classical.byContradiction
  intro u
  apply h
  intro n s e f
  have c : Cierre n := Classical.byContradiction (fun z => u ⟨n,by omega,z⟩)
  obtain ⟨t,g,v⟩ := c
  rw [unica f g,show M=24*n+16 by omega]
  exact v

theorem igual (e : M=24*n+16) (p : ¬Primera M x n) :
    Primera M x a ↔ Primera (M+1) x a := by
  constructor
  · rintro ⟨i,d,b⟩
    have z : a≠n := by
      rintro rfl
      exact p ⟨i,d,b⟩
    exact ⟨i,⟨by have := d.1; omega,d.2⟩,fun j g k t =>
      b j g k ⟨by have := t.1; omega,t.2⟩⟩
  rintro ⟨i,d,b⟩
  have u (j : Nat) (v : j<i) : Limpio M (iterar j x) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro k t
      by_cases g : k=n
      · subst k
        exact p ⟨j,t,fun l r => ih l r (by omega)⟩
      exact b j v k ⟨by have := t.1; omega,t.2⟩
  exact ⟨i,⟨by have := d.1; omega,d.2⟩,u⟩

theorem otra (e : M=24*n+16) (r : Red (M+1) x y) (b : x≤M) (d : y≤M)
    (p : ¬Primera M x n) (q : ¬Primera M y n) : Red M x y := by
  have h := limites r
  apply (conexion h.1 b h.2.2.1 d).mpr
  refine ⟨reunion r,fun a => ?_⟩
  rw [igual e p,igual e q,PrimeraMarca.conserva r]

theorem misma (p : Primera M x n) (q : Primera M y n)
    (g : 0<x) (b : x≤M) (h : 0<y) (d : y≤M) : Red M x y := by
  obtain ⟨_,s,f,r⟩ := (exacto g b).mp p
  obtain ⟨_,t,v,u⟩ := (exacto h d).mp q
  rw [unica f v] at r
  exact .unir r (.vuelta u)

theorem toca (e : M=24*n+16) (p : Pierde M x) :
    ∃ u, 0<u ∧ u≤M ∧ Primera M u n ∧ Red (M+1) x u := by
  obtain ⟨m,y,r,b⟩ := p
  have g := m.1
  have a := m.2.1
  by_cases t : Primera M x n
  · exact ⟨x,by omega,a,t,.base (by omega) (by omega)⟩
  refine ⟨y,(limites r).2.2.1,by omega,?_,r⟩
  exact Classical.byContradiction fun z => Nat.not_le.mpr b
    (m.2.2 _ (otra e r a (by omega) t z))

theorem juntos (p : Pierde M x) (q : Pierde M y) : Red (M+1) x y := by
  obtain ⟨n,e,_⟩ := indice p
  obtain ⟨u,g,b,t,r⟩ := toca e p
  obtain ⟨v,h,d,a,w⟩ := toca e q
  exact .unir (.unir r (ampliar (Nat.le_succ _) (misma t a g b h d))) (.vuelta w)

end SaltoMinimo
#print axioms SaltoMinimo.indice
#print axioms SaltoMinimo.igual
#print axioms SaltoMinimo.otra
#print axioms SaltoMinimo.misma
#print axioms SaltoMinimo.juntos
