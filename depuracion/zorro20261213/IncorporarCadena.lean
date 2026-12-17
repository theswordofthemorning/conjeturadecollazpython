/- Localizar la incorporación a un circuito por el primer precio al
   que existe una vuelta. Todos los nodos de la cadena se incorporan juntos. -/
import CeldasLongitud
namespace IncorporarCadena
open EmparejarTecho EmparejarFuente RecordFuente FuenteTerminal PrimeraMarca
variable {M R i j n x y s : Nat}

theorem nueva (p : Ruta (M+1) i x y) :
    Ruta M i x y ∨ ∃ n s j, M=24*n+16 ∧ Fuente n s ∧ Ruta M j x s := by
  induction i generalizing x with
  | zero => exact Or.inl p
  | succ i ih =>
    obtain ⟨z,⟨k,f,t,g⟩,u⟩ := p
    by_cases e : 24*k+17≤M
    · have a : Activa M x z := ⟨k,f,t,e⟩
      rcases ih u with v|⟨n,s,j,d,w,b⟩
      · exact Or.inl ⟨z,a,v⟩
      exact Or.inr ⟨n,s,j+1,d,w,z,a,b⟩
    exact Or.inr ⟨k,x,0,by omega,f,rfl⟩

theorem primero (p : Nodo x) (d : ¬Circuito M x) (c : Circuito R x) :
    ∃ n, M<24*n+17 ∧ 24*n+17≤R ∧ Primera (24*n+16) x n ∧
      ¬Circuito (24*n+16) x ∧ Circuito (24*n+17) x := by
  obtain ⟨L,⟨i,v⟩,a⟩ := OctavaDoble.primero (P:=fun L => Circuito L x) c
  have g : M<L := Nat.lt_of_not_le fun t => d ⟨i,crecer v t⟩
  have q : L≤R := Nat.le_of_not_lt fun t => a R t c
  cases L with
  | zero => omega
  | succ L =>
    rcases nueva v with z|⟨n,s,j,e,f,r⟩
    · exact False.elim (a L (by omega) ⟨i,z⟩)
    subst L
    have u := CorteCircuito.quitar p f (crecer r (Nat.le_succ _))
    exact ⟨n,g,q,u.2.1,u.2.2,i,v⟩

theorem mismo (p : Ruta M i x y) (b : M≤24*n+16)
    (u : Primera (24*n+16) x n) (w : ¬Circuito (24*n+16) x)
    (v : Circuito (24*n+17) x) (g : 0<x) (a : x≤M) :
    Primera (24*n+16) y n ∧ ¬Circuito (24*n+16) y ∧ Circuito (24*n+17) y := by
  have z := crecer p b
  have r := RecordFuente.activa z (TechoTerminal.Red.base g (Nat.le_trans a b))
  exact ⟨(conserva r).mpr u,fun t => w ((camino z).mpr t),
    (camino (crecer z (Nat.le_succ _))).mp v⟩

end IncorporarCadena
#print axioms IncorporarCadena.nueva
#print axioms IncorporarCadena.primero
#print axioms IncorporarCadena.mismo
