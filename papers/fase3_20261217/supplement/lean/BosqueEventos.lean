/- Fuentes distintas que son primera marca de algún origen pequeño.
   Se permite que cada fuente se detecte a un techo diferente. -/
import UnionOrbitas
namespace BosqueEventos
open Salidas PrimeraMarca UnirTramos UnionOrbitas
variable {m i j n Y L h k q : Nat} {f : Nat → Nat}

theorem acotar (b : m≤24*n+17) (p : EsperaMarcas.Fecha (24*n+16) m n i)
    (u : j≤i) : 2*(iterar j m+1)≤9*(24*n+17+1) := by
  have g : ∀ a, a≤i → Limpio (24*n+17) (iterar a m) := by
    intro a t r c
    by_cases e : a=i
    · subst a
      have := c.1
      have := p.1.2.symm.trans c.2
      omega
    exact p.2 a (by omega) r ⟨by have := c.1; omega,c.2⟩
  generalize v : i-j=d
  induction d generalizing j with
  | zero =>
    rw [show j=i by omega]
    have := (formas.mp p.1).2
    omega
  | succ d ih =>
    by_cases e : iterar j m%2=0
    · exact (PicoOrdinario.parHasta b g j u e).1
    have a := ih (j:=j+1) (by omega) (by omega)
    rw [sumar j 1] at a
    change 2*(T (iterar j m)+1)≤_ at a
    rw [T,if_neg e] at a
    omega

def Detectada (Y L n : Nat) := 24*n+17≤L ∧
  ∃ m, 0<m ∧ m≤Y ∧ m≤24*n+17 ∧ Primera (24*n+16) m n

theorem indice (l : Lista (2^h) f k) (a : Contiene f k Y)
    (t : 9*(L+1)≤2*2^h) (p : Detectada Y L n) :
    ∃ i, i<k ∧ T (T (f i))=27*n+20 := by
  obtain ⟨c,m,b,y,d,j,e⟩ := p
  have r : ∀ i, i≤j → iterar i m<2^h := by
    intro i u
    have := acotar d (i:=j) (n:=n) e u
    omega
  obtain ⟨i,w,z⟩ := incluir l a b y r
  exact ⟨i,w,by rw [z]; exact e.1.2⟩

theorem cantidad {A : Nat → Nat} (b : Y<2^h) (s : 3^q≤2^h) (t : 9*(L+1)≤2*2^h)
    (p : ∀ i, i<k → Detectada Y L (A i)) (d : ∀ i j, i<j → j<k → A i≠A j) :
    k≤CapasPrefijos.bosque q h 0+Y*TramosDisjuntos.borde h := by
  obtain ⟨f,v,l,a,c⟩ := UnionOrbitas.cota b s
  have r (i : Nat) : ∃ j, i<k → j<v ∧ T (T (f j))=27*A i+20 := by
    by_cases u : i<k
    · obtain ⟨j,w⟩ := indice l a t (p i u)
      exact ⟨j,fun _ => w⟩
    exact ⟨0,fun g => False.elim (u g)⟩
  let z := fun i => Classical.choose (r i)
  have e (i : Nat) (u : i<k) : z i<v ∧ T (T (f (z i)))=27*A i+20 :=
    Classical.choose_spec (r i) u
  apply Nat.le_trans _ c
  apply Franjas.palomar z (fun i u => (e i u).1)
  intro i j u w eq
  have g := (e i (by omega)).2
  rw [eq,(e j w).2] at g
  exact d i j u w (by omega)

end BosqueEventos
#print axioms BosqueEventos.acotar
#print axioms BosqueEventos.indice
#print axioms BosqueEventos.cantidad
