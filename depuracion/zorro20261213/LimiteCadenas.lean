/- En cada componente los terminales sin circuito activo se
   clasifican por demora, primera marca común o máximo compartido. -/
import MomentoFechas
namespace LimiteCadenas
open Salidas PrimeraMarca EmparejarTecho EmparejarFuente MinimosTecho
open EsperaMarcas EventoMaximo TechoTerminal
variable {h Y M n k x y m i : Nat}

def Llega (x h n : Nat) :=
  ∃ i, i<h ∧ (iterar i x=36*n+26 ∨ iterar i x=108*n+80)

def Temprana (M h x n : Nat) := Primera M x n ∧ Llega x h n

def Comun (Y h x n : Nat) :=
  x<24*n+17 ∧ BosqueEventos.Detectada Y (24*n+17) n ∧ Llega x h n

theorem clasificar (p : Nodo x) (b : x≤M) (s : ¬Circuito M x) (g : Y<x) (h : Nat) :
    (∃ n, Temprana M h x n) ∨ Y<iterar h x ∨ ∃ n, Comun Y h x n := by
  by_cases e : ∃ i, i<h ∧ ∃ n, Evento M (iterar i x) n
  · obtain ⟨i,v,w⟩ := e
    obtain ⟨j,⟨n,f⟩,t⟩ := OctavaDoble.primero
      (P:=fun j => ∃ n, Evento M (iterar j x) n) w
    have u : j≤i := Nat.le_of_not_lt fun a => t i a w
    exact Or.inl ⟨n,⟨j,f,fun l r k a => t l r ⟨k,a⟩⟩,j,by omega,(formas.mp f).2⟩
  by_cases d : Y<iterar h x
  · exact Or.inr (Or.inl d)
  have a : Cabe x h M := ⟨b,fun i w n t => e ⟨i,w,n,t⟩⟩
  obtain ⟨n,i,m,u,_,t,f,v,w,r⟩ := compartir p (by omega : iterar h x<x) a s
  exact Or.inr (Or.inr ⟨n,u,⟨Nat.le_refl _,m,by have := v.1; omega,
    by omega,v.2.1,r⟩,i,t,(formas.mp f.1).2⟩)

theorem componente (p : Temprana M h x n) (q : Temprana M h y k)
    (v : Red M x y) : n=k := DetectorTecho.unicoEvento ((conserva v).mp p.1) q.1

theorem alto (p : Temprana M h x n) :
    ∃ i, i<h ∧ M<iterar i x ∧ (iterar i x=36*n+26 ∨ iterar i x=108*n+80) := by
  obtain ⟨⟨_,f,_⟩,i,t,a⟩ := p
  exact ⟨i,t,by have := f.1; omega,a⟩

theorem incluir (p : Comun Y h x n) (b : 24*n+17≤M) : BosqueEventos.Detectada Y M n :=
  ⟨b,p.2.1.2⟩

theorem cadena (p : Minimo M m) (v : Ruta M i m x) (d : Nodo x) (g : Y<x) (h : Nat) :
    (∃ n, Primera M m n ∧ Temprana M h x n) ∨ Y<iterar h x ∨ ∃ n, Comun Y h x n := by
  have r := recorrer v (Red.base (by have := d.1; omega : 0<x)
    (by
      cases i with
      | zero => change m=x at v; rw [← v]; exact p.2.1
      | succ i =>
        obtain ⟨_,_,t⟩ := ultima v
        exact (limites (red t)).2.2.2))
  rcases clasificar d (limites r).2.2.2 (CadenaTecho.separados p.2.2 v) g h with ⟨n,u⟩|w
  · exact Or.inl ⟨n,(conserva r).mpr u.1,u⟩
  exact Or.inr w

end LimiteCadenas
#print axioms LimiteCadenas.clasificar
#print axioms LimiteCadenas.componente
#print axioms LimiteCadenas.alto
#print axioms LimiteCadenas.cadena
