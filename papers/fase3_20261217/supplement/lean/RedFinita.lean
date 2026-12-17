/- Decidir una conexión usando dos tramos finitos, sin construir
   el grafo. En ausencia de marca exterior ambos tramos ya repiten. -/
import PlazoMarca
namespace RedFinita
open Salidas PrimeraMarca DetectorTecho ConexionMarca TechoTerminal
open LongitudAcotada PlazoMarca
variable {M k x y n : Nat}

def Detecta (M k x n : Nat) :=
  ∃ j, j≤plazo k ∧ Evento M (iterar j x) n ∧ ∀ i, i<j → Limpio M (iterar i x)

def Libre (M k x : Nat) := ∀ j, j≤plazo k → Limpio M (iterar j x)

def Cruce (k x y : Nat) :=
  ∃ i j, i≤limite k ∧ j≤limite k ∧ iterar i x=iterar j y

def Prueba (M k x y : Nat) :=
  (∃ n, Detecta M k x n ∧ Detecta M k y n) ∨
  (Libre M k x ∧ Libre M k y ∧ Cruce k x y)

theorem primera (a : 0<x) (b : x≤M) (c : escala M k) :
    Primera M x n ↔ Detecta M k x n := by
  constructor
  · rintro ⟨j,t,p⟩
    exact ⟨j,detectar a b c t p,t,p⟩
  rintro ⟨j,_,t,p⟩
  exact ⟨j,t,p⟩

theorem comprimir (a : 0<x) (b : x≤M) (c : escala M k)
    (u : Libre M k x) (d : Nat) : ∃ i, i≤limite k ∧ iterar i x=iterar d x := by
  obtain ⟨i,j,p,q,t⟩ := repite a b c u
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : d≤limite k
    · exact ⟨d,h,rfl⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : j≤d)
    rw [sumar j,← t,← sumar]
    exact ih (i+l) (by omega)

theorem exacta (a : 0<x) (b : x≤M) (d : 0<y) (e : y≤M) (c : escala M k) :
    Red M x y ↔ Prueba M k x y := by
  constructor
  · intro r
    obtain ⟨⟨i,j,h⟩,v⟩ := (conexion a b d e).mp r
    by_cases p : ∃ n, Primera M x n
    · obtain ⟨n,t⟩ := p
      exact Or.inl ⟨n,(primera a b c).mp t,(primera d e c).mp ((v n).mp t)⟩
    have l : Libre M k x := (finito a b c).mp (ausencia.mpr fun n u => p ⟨n,u⟩)
    have w : Libre M k y := (finito d e c).mp
      (ausencia.mpr fun n u => p ⟨n,(v n).mpr u⟩)
    obtain ⟨g,q,t⟩ := comprimir a b c l i
    obtain ⟨f,z,o⟩ := comprimir d e c w j
    exact Or.inr ⟨l,w,g,f,q,z,by rw [t,o,h]⟩
  rintro (⟨n,v,w⟩|⟨s,t,i,j,_,_,r⟩)
  · obtain ⟨_,_,f,p⟩ := (exacto a b).mp ((primera a b c).mpr v)
    obtain ⟨_,_,g,q⟩ := (exacto d e).mp ((primera d e c).mpr w)
    rw [← FuenteTerminal.unica f g] at q
    exact .unir p (.vuelta q)
  have l := ausencia.mp ((finito a b c).mpr s)
  have w := ausencia.mp ((finito d e c).mpr t)
  exact (conexion a b d e).mpr ⟨⟨i,j,r⟩,fun n =>
    ⟨fun p => False.elim (l n p),fun p => False.elim (w n p)⟩⟩

theorem aUno (a : 0<x) (b : x≤M) (c : escala M k) :
    Red M x 1 ↔ Libre M k x ∧ ∃ i, i≤limite k ∧ iterar i x=1 := by
  rw [uno a b]
  constructor
  · rintro ⟨⟨j,h⟩,t⟩
    have v := (finito a b c).mp t
    obtain ⟨i,w,r⟩ := comprimir a b c v j
    exact ⟨v,i,w,by rwa [r]⟩
  rintro ⟨v,i,_,t⟩
  exact ⟨⟨i,t⟩,(finito a b c).mpr v⟩

end RedFinita
#print axioms RedFinita.primera
#print axioms RedFinita.comprimir
#print axioms RedFinita.exacta
#print axioms RedFinita.aUno
