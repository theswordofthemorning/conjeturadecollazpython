/- Dos vértices se conectan bajo M exactamente cuando sus órbitas se
   encuentran y tienen la misma primera marca exterior, incluida su ausencia. -/
import DetectorTecho
namespace ConexionMarca
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal TechoTerminal MinimosTecho
open FronteraTecho PersistenciaTecho PrimeraMarca DetectorTecho
variable {M x y k n : Nat}

def Cabe (M x : Nat) :=
  ∀ i n, iterar (i+2) x=27*n+20 → 24*n+17≤M

theorem ausencia : Cabe M x ↔ ∀ n, ¬Primera M x n := by
  constructor
  · rintro h n ⟨i,a,_⟩
    have b := h i n (by rw [sumar]; exact a.2)
    exact Nat.not_lt_of_ge b a.1
  intro h i n e
  have p (j : Nat) : Limpio M (iterar j x) := by
    induction j using Nat.strongRecOn with
    | ind j ih => exact fun k u => h k ⟨j,u,ih⟩
  exact Nat.le_of_not_lt fun b => p i n ⟨b,by rw [sumar] at e; exact e⟩

theorem resto (a : 0<x) (b : x≤M) (p : Cabe M x) (q : ¬Red M x 1) :
    ∃ m, Red M x m ∧ Exceso M m := by
  have g (y : Nat) (r : Red M x y) : ∃ m, Red M x m ∧ Minimo M m := by
    induction y using Nat.strongRecOn with
    | ind y ih =>
      by_cases t : ∃ z, Red M y z ∧ z<y
      · obtain ⟨z,u,w⟩ := t
        exact ih _ w (.unir r u)
      have v := limites r
      have h : y≠1 := by intro e; subst y; exact q r
      exact ⟨y,r,by omega,by omega,fun z h => Nat.le_of_not_lt (fun e => t ⟨z,h,e⟩)⟩
  obtain ⟨m,r,u⟩ := g x (.base a b)
  refine ⟨m,r,u,?_⟩
  rintro ⟨s,t,n,f,v⟩
  exact ausencia.mp p n (directa f v (.unir r t))

theorem uno (a : 0<x) (b : x≤M) : Red M x 1 ↔ Copa.Llega x ∧ Cabe M x := by
  constructor
  · intro r
    exact ⟨(CicloTecho.mismoFin r).mpr ⟨0,rfl⟩,ausencia.mpr fun _ p => DetectorTecho.sinUno p r⟩
  rintro ⟨h,p⟩
  apply Classical.byContradiction
  intro q
  obtain ⟨m,r,u⟩ := resto a b p q
  obtain ⟨j,t⟩ := (CicloTecho.mismoFin r).mp h
  have := permanente u j
  have := u.1.1
  omega

theorem conexion (a : 0<x) (b : x≤M) (c : 0<y) (d : y≤M) :
    Red M x y ↔ Copa.Junta x y ∧ ∀ n, Primera M x n ↔ Primera M y n := by
  constructor
  · exact fun r => ⟨reunion r,fun _ => PrimeraMarca.conserva r⟩
  rintro ⟨j,t⟩
  by_cases p : ∃ n, Primera M x n
  · obtain ⟨n,u⟩ := p
    obtain ⟨_,s,f,r⟩ := (exacto a b).mp u
    obtain ⟨_,z,g,w⟩ := (exacto c d).mp ((t n).mp u)
    rw [← unica f g] at w
    exact .unir r (.vuelta w)
  have v : Cabe M x := ausencia.mpr fun n h => p ⟨n,h⟩
  have w : Cabe M y := ausencia.mpr fun n h => p ⟨n,(t n).mpr h⟩
  by_cases h : Copa.Llega x
  · exact .unir ((uno a b).mpr ⟨h,v⟩) (.vuelta ((uno c d).mpr ⟨(Copa.mismo_fin j).mp h,w⟩))
  obtain ⟨m,r,u⟩ := resto a b v (fun r => h ((uno a b).mp r).1)
  obtain ⟨l,o,q⟩ := resto c d w (fun r => h ((Copa.mismo_fin j).mpr ((uno c d).mp r).1))
  have e := separa u q (TresUnos.trans (reunion (.vuelta r)) (TresUnos.trans j (reunion o)))
  subst l
  exact .unir r (.vuelta o)

end ConexionMarca
#print axioms ConexionMarca.ausencia
#print axioms ConexionMarca.uno
#print axioms ConexionMarca.conexion
