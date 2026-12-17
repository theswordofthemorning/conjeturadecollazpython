/- El primer coste que sobrepasa el techo en la cadena coincide
   con el primer evento de T mientras el circuito no esté completo. -/
import PrecioCircuito
namespace RecordFuente
open Salidas TechoTerminal MinimosTecho FuenteTerminal PrimeraMarca
open EmparejarFuente EmparejarTecho
variable {M N x y z n m s i j : Nat}

def Salida (M x n : Nat) := M<24*n+17 ∧ ∃ i s, Ruta M i x s ∧ Fuente n s

theorem transportar (p : Activa M x y) : Circuito M x ↔ Circuito M y := by
  constructor
  · rintro ⟨k,z,t,a⟩
    rw [← destino (par p) (par t)] at a
    exact ⟨k,EmparejarTecho.sumar a (show Ruta M 1 x y from ⟨y,p,rfl⟩)⟩
  rintro ⟨k,q⟩
  obtain ⟨z,t,a⟩ := ultima q
  rw [← origen (par p) (par a)] at t
  exact ⟨k,y,p,t⟩

theorem camino (p : Ruta M i x y) : Circuito M x ↔ Circuito M y := by
  induction i generalizing x with
  | zero => change x=y at p; rw [p]
  | succ i ih =>
    obtain ⟨z,t,q⟩ := p
    exact (transportar t).trans (ih q)

theorem activa (p : Ruta M i x y) (r : Red M x z) : Red M y z := by
  induction i generalizing x with
  | zero => change x=y at p; rwa [← p]
  | succ i ih =>
    obtain ⟨w,t,b⟩ := p
    exact ih b (.unir (.vuelta (red t)) r)

theorem desde (p : Ruta M i m x) (t : Ruta M j m s) (d : Cerrada M s) :
    ∃ k, Ruta M k x s := by
  have a : i≤j := by
    apply Nat.le_of_not_lt
    intro g
    have b := cortar t p (by omega)
    rw [show i-j=i-j-1+1 by omega] at b
    obtain ⟨z,u,_⟩ := b
    exact sinSalida d u
  exact ⟨j-i,cortar p t a⟩

theorem exacta (p : Nodo x) (b : x≤M) :
    Salida M x n ↔ Primera M x n ∧ ¬Circuito M x := by
  have a : 0<x := by have := p.1; omega
  constructor
  · rintro ⟨g,i,s,t,f⟩
    have d := activa t (Red.base a b)
    refine ⟨DetectorTecho.directa f g (.vuelta d),fun u => ?_⟩
    obtain ⟨_,_,v,_⟩ := (camino t).mp u
    exact sinSalida ⟨n,f,g⟩ v
  rintro ⟨u,q⟩
  obtain ⟨h,s,f,r⟩ := (DetectorTecho.exacto a b).mp u
  obtain ⟨m,v,w⟩ := PrecioMinimo.menorDe a b
  obtain ⟨i,t⟩ := (CadenaTecho.clasificar p v w).resolve_right q
  obtain ⟨j,d⟩ := CadenaTecho.cerrada f h (.unir (.vuelta r) v) w
  obtain ⟨k,e⟩ := desde t d ⟨n,f,h⟩
  exact ⟨h,k,s,e,f⟩

theorem mantener (u : Salida M x n) (b : M≤N) (v : N<24*n+17) : Salida N x n := by
  obtain ⟨_,i,s,t,f⟩ := u
  exact ⟨v,i,s,crecer t b,f⟩

theorem apertura (u : Salida M x n) (f : Fuente n s) :
    Circuito (24*n+17) x ↔ Circuito (24*n+17) s := by
  obtain ⟨a,i,z,p,t⟩ := u
  rw [unica f t]
  exact camino (crecer p (Nat.le_of_lt a))

end RecordFuente
#print axioms RecordFuente.camino
#print axioms RecordFuente.exacta
#print axioms RecordFuente.mantener
#print axioms RecordFuente.apertura
