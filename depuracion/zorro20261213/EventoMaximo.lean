/- Una caída de un terminal sin circuito produce un evento de
   precio máximo y un mínimo pequeño con ese mismo evento. -/
import RecordRayo
import AntesDelEvento
namespace EventoMaximo
open Salidas TechoTerminal MinimosTecho PrimeraMarca EmparejarFuente
open EmparejarTecho RecordFuente PersistenciaTecho EsperaMarcas
variable {M x y h L m n : Nat}

def Cabe (x h L : Nat) := x≤L ∧ ∀ j, j<h → Limpio L (iterar j x)

theorem redFinal (p : Nodo x) (v : iterar h x<x) (u : Cabe x h L) :
    Red L x (iterar h x) := by
  have a := p.1
  have b := u.1
  apply (ConexionMarca.conexion (by omega) b (TerminalesHuella.positivo (by omega) _)
    (by omega)).mpr
  exact ⟨⟨h,0,rfl⟩,AntesDelEvento.desplazar u.2⟩

theorem ultimo (p : Nodo x) (v : iterar h x<x) (u : Cabe x h M) :
    ∃ n i, x<24*n+17 ∧ 24*n+17≤M ∧ i<h ∧ Fecha (24*n+16) x n i ∧
      Red (24*n+17) x (iterar h x) := by
  obtain ⟨L,t,g⟩ := OctavaDoble.primero (P:=Cabe x h) u
  have r := redFinal p v t
  have a : x<L := by
    have b := t.1
    by_cases e : x=L
    · rw [← e] at r
      have := (CoberturaPrecio.aislado p.2 r).mp rfl
      omega
    omega
  have b : L≤M := Nat.le_of_not_lt fun z => g M z u
  cases L with
  | zero => omega
  | succ L =>
    have z : ∃ j, j<h ∧ ∃ n, Evento L (iterar j x) n := by
      apply Classical.byContradiction
      intro q
      exact g L (by omega) ⟨by omega,fun j d n e => q ⟨j,d,n,e⟩⟩
    obtain ⟨j,d,w⟩ := z
    obtain ⟨i,⟨n,e⟩,s⟩ := OctavaDoble.primero
      (P:=fun i => ∃ n, Evento L (iterar i x) n) w
    have f : i≤j := Nat.le_of_not_lt fun q => s j q w
    have c : 24*n+17≤L+1 := Nat.le_of_not_lt fun l => t.2 i (by omega) n ⟨l,e.2⟩
    have := e.1
    have eq : L=24*n+16 := by omega
    subst L
    exact ⟨n,i,a,b,by omega,⟨e,fun k u l t => s k u ⟨l,t⟩⟩,r⟩

theorem conservar (a : Salida (24*n+16) x n) (p : ¬Circuito (24*n+17) x)
    (g : Minimo (24*n+16) m) (r : Red (24*n+16) x m) : Minimo (24*n+17) m := by
  obtain ⟨b,i,s,t,f⟩ := a
  have c := g.2.1
  refine ⟨g.1,by omega,fun y w => Nat.le_of_not_lt fun v => p ?_⟩
  have u : SaltoMinimo.Pierde (24*n+16) m := ⟨g,y,w,v⟩
  have z := (PrecioCircuito.coincide f rfl u).mpr (activa t r)
  exact (camino (crecer t (Nat.le_succ _))).mpr z

theorem compartir (p : Nodo x) (v : iterar h x<x) (u : Cabe x h M)
    (z : ¬Circuito M x) :
    ∃ n i m, x<24*n+17 ∧ 24*n+17≤M ∧ i<h ∧ Fecha (24*n+16) x n i ∧
      Minimo (24*n+17) m ∧ m≤iterar h x ∧ Primera (24*n+16) m n := by
  obtain ⟨n,i,a,b,d,e,r⟩ := ultimo p v u
  have q : Primera (24*n+16) x n := ⟨i,e⟩
  have sin {L : Nat} (w : L≤M) : ¬Circuito L x := by
    rintro ⟨j,t⟩
    exact z ⟨j,crecer t w⟩
  have l := (exacta p (by omega : x≤24*n+16)).mpr ⟨q,sin (by omega)⟩
  obtain ⟨m,s,g⟩ := DetectorTecho.minimo q
    (Red.base (by have := p.1; omega) (by omega : x≤24*n+16))
  have y := conservar l (sin b) g s
  exact ⟨n,i,m,a,b,d,e,y,y.2.2 _ (.unir (.vuelta (ampliar (Nat.le_succ _) s)) r),
    (PrimeraMarca.conserva s).mp q⟩

end EventoMaximo
#print axioms EventoMaximo.ultimo
#print axioms EventoMaximo.conservar
#print axioms EventoMaximo.compartir
