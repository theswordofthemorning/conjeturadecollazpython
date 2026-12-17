/- Plazo ajustado para la primera marca o la primera repetición.
   La anchura h se elige ahora bit por bit. -/
import LongitudBinomial
import RedFinita
namespace PlazoBinomial
open Salidas PrimeraMarca ConexionMarca TiempoTecho LongitudBinomial
variable {x M h q i n : Nat}

def ajuste (M h q : Nat) := 9*(M+1)≤2*2^h ∧ 3^q≤2^h
def plazo (h q : Nat) := limite h q+h
def Libre (M h q x : Nat) := ∀ i, i≤plazo h q → Limpio M (iterar i x)

theorem repite (a : 0<x) (b : x≤M) (c : ajuste M h q)
    (p : Libre M h q x) :
    ∃ i j, i<j ∧ j≤limite h q ∧ iterar i x=iterar j x := by
  have v := PlazoMarca.localGeneral (L:=limite h q) b c.1 p
  apply Classical.byContradiction
  intro e
  have w : LongitudAcotada.Distintos x (limite h q+1) :=
    fun i j g u y => e ⟨i,j,g,by omega,y⟩
  have := longitud a (v 0 (by omega)) (fun i l => v i (by omega)) w c.2
  omega

theorem detectar (a : 0<x) (b : x≤M) (c : ajuste M h q)
    (t : Evento M (iterar i x) n) (v : ∀ j, j<i → Limpio M (iterar j x)) :
    i≤plazo h q := by
  apply Nat.le_of_not_lt
  intro g
  obtain ⟨j,l,d,u,w⟩ := repite a b c (fun z y => v z (by omega))
  have p : Antes x (iterar i x) i := by
    intro k r e
    have y := v k r
    rw [e] at y
    exact y n t
  unfold plazo at g
  exact sinVuelta (show iterar i x=iterar i x from rfl) p d (by omega) w

theorem ausencia (a : 0<x) (b : x≤M) (c : ajuste M h q) :
    Cabe M x ↔ Libre M h q x := by
  constructor
  · exact fun u j _ i t => Nat.not_lt_of_ge (u j i (by rw [sumar]; exact t.2)) t.1
  intro u
  apply ConexionMarca.ausencia.mpr
  rintro n ⟨i,t,v⟩
  exact u i (detectar a b c t v) n t

theorem final (a : 0<x) (b : x≤M) (c : ajuste M h q) (u : Libre M h q x) :
    ∀ d, ∃ i, i≤limite h q ∧ iterar i x=iterar d x := by
  obtain ⟨i,j,p,t,z⟩ := repite a b c u
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases g : d≤limite h q
    · exact ⟨d,g,rfl⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : j≤d)
    rw [sumar j,← z,← sumar]
    exact ih (i+l) (by omega)

end PlazoBinomial
#print axioms PlazoMarca.localGeneral
#print axioms PlazoBinomial.repite
#print axioms PlazoBinomial.detectar
#print axioms PlazoBinomial.ausencia
#print axioms PlazoBinomial.final
