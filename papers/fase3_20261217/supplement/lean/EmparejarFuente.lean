/- Emparejamiento parcial entre terminales. La fuente de una altura
   apunta al mínimo que desaparece al activarla. -/
import CoberturaPrecio
namespace EmparejarFuente
open Salidas TechoTerminal MinimosTecho SaltoMinimo PrecioMinimo TerminalesHuella
open PersistenciaTecho FuenteTerminal NacimientoTecho CoberturaPrecio
variable {x y z s t m M n k : Nat}

def Nodo (x : Nat) := 1<x ∧ Terminal x
def Par (x y : Nat) := ∃ n, Fuente n x ∧ Pierde (24*n+16) y
def Raiz (x : Nat) := Nodo x ∧ ∀ y, ¬Par y x
def Extremo (x : Nat) := Nodo x ∧ ∀ y, ¬Par x y

theorem nodo (p : Fuente n x) : Nodo x := ⟨by have := (valor p).2; omega,p.2⟩

theorem extremos (p : Par x y) : Nodo x ∧ Nodo y := by
  obtain ⟨_,f,q⟩ := p
  exact ⟨nodo f,q.1.1,terminal q.1⟩

theorem destino (p : Par x y) (q : Par x z) : y=z := by
  obtain ⟨_,f,u⟩ := p
  obtain ⟨_,g,v⟩ := q
  rw [FuenteTerminal.indice f g] at u
  exact unico u v

theorem origen (p : Par x z) (q : Par y z) : x=y := by
  obtain ⟨n,f,u⟩ := p
  obtain ⟨k,g,v⟩ := q
  obtain ⟨⟨a,r,d⟩,b⟩ := (exacto u.1.2.1).mpr u
  obtain ⟨⟨c,t,e⟩,h⟩ := (exacto v.1.2.1).mpr v
  have := b _ _ t e
  have := h _ _ r d
  rw [show n=k by omega] at f
  exact unica f g

theorem junta (f : Fuente n x) (p : Pierde (24*n+16) y) : Red (24*n+17) x y := by
  obtain ⟨u,a,b,t,r⟩ := toca rfl p
  obtain ⟨_,s,g,v⟩ := (DetectorTecho.exacto a b).mp t
  rw [unica f g]
  exact .vuelta (.unir r (ampliar (Nat.le_succ _) v))

theorem encuentro (p : Par x y) : Copa.Junta x y := by
  obtain ⟨n,f,t⟩ := p
  exact reunion (junta f t)

theorem cierra (f : Fuente n x) : Extremo x ↔ Cierre n := by
  constructor
  · intro u
    apply Classical.byContradiction
    intro h
    obtain ⟨m,p⟩ := (PrecioMinimo.existe n).mpr h
    exact u.2 _ ⟨n,f,p⟩
  intro c
  refine ⟨nodo f,?_⟩
  rintro y ⟨k,g,p⟩
  rw [FuenteTerminal.indice g f] at p
  exact (PrecioMinimo.existe n).mp ⟨y,p⟩ c

theorem previa (p : Nodo x) (r : Red M x y) (b : y<x) :
    ∃ s, Par s x ∧ Red M s x := by
  have a : Minimo x x := ⟨p.1,Nat.le_refl _,fun z t =>
    Nat.le_of_eq ((aislado p.2 t).mp rfl).symm⟩
  obtain ⟨H,g,d,h⟩ := hallar a r b
  cases H with
  | zero => omega
  | succ H =>
    have v := (exacto (by omega : x≤H)).mp h
    obtain ⟨n,e,_⟩ := SaltoMinimo.indice v
    subst H
    have f : Fuente n (PrioridadR.inicial (16*n+11)) := PrioridadR.selector _ (by omega)
    exact ⟨_,⟨n,f,v⟩,ampliar d (junta f v)⟩

theorem raiz (p : Nodo x) :
    Raiz x ↔ ∀ y, 0<y → Copa.Junta x y → x≤y := by
  constructor
  · intro h y g u
    obtain ⟨M,t⟩ := (libre (by have := p.1; omega) g).mpr u
    exact Nat.le_of_not_lt fun b => by
      obtain ⟨s,f,_⟩ := previa p t b
      exact h.2 s f
  intro h
  refine ⟨p,?_⟩
  rintro y ⟨n,f,u,⟨z,t,b⟩⟩
  exact Nat.not_le.mpr b (h z (limites t).2.2.1 (reunion t))

end EmparejarFuente
#print axioms EmparejarFuente.destino
#print axioms EmparejarFuente.origen
#print axioms EmparejarFuente.encuentro
#print axioms EmparejarFuente.cierra
#print axioms EmparejarFuente.previa
#print axioms EmparejarFuente.raiz
