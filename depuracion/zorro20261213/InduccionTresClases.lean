/- Se impone el filtro combinado sólo en la parte que requiere un primer
   extremo sin contacto. La pareja excepcional se verifica directamente. -/
import TresClasesIzquierda
import ContinuarFiltroTres
namespace InduccionTresClases
open Salidas RaicesGrafo ProgresionesVisitante TresClasesIzquierda
open InduccionAisladas InyeccionRaices FalloMenor

def altura (k : Nat) := max 20 k.log2
def plazo (k : Nat) := 6*altura k/5
def Candidato (k : Nat) := Tres k ∧ SelectorTres.permitido k=true ∧
    k%2^20 ∈ FiltroTres.restos

def Derecha (k H : Nat) :=
  Apoyo k H (9*k+2) → ¬Apoyo k H (81*k+20) → ¬Directa k H → Bien k

def Izquierda (k H : Nat) :=
  (¬Apoyo k H (9*k+2) → ¬Directa k H → Bien k) ∧
  (Aislada H k → Alta k H k → Auxilio k)

set_option maxRecDepth 5000 in
theorem resuelta : Ambos 39768215 :=
  ⟨⟨287,by decide +kernel⟩,⟨306,by decide +kernel⟩⟩

theorem filtrar {k H : Nat} (p : 0<k) (w : k≠39768215) (t : plazo k≤H)
    (f : ¬Contacto H k (9*k+2)) : Candidato k := by
  have e : 20≤altura k := Nat.le_max_left _ _
  have m : k<2^(altura k+1) := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.le_max_right _ _) 1))
  unfold plazo at t
  have g := (tres p m e t f).resolve_right (fun h => w h.1)
  refine ⟨g,(FiltroTres.caracterizacion p).mp ?_⟩
  rintro ⟨i,a,l,b,j,u,r,y,v⟩
  exact f ⟨l,b,i,j,u,r,by omega,by omega,v⟩

theorem separar {k H : Nat} (p : 0<k) (t : plazo k≤H) :
    Tarea k H ↔ Derecha k H ∧ (Candidato k → Izquierda k H) := by
  constructor
  · intro a
    exact ⟨fun _ v d => a.1 d (Or.inr v),
      fun _ => ⟨fun v d => a.1 d (Or.inl v),a.2⟩⟩
  rintro ⟨d,i⟩
  by_cases b : k=39768215
  · subst k; exact necesaria resuelta
  constructor
  · intro r f
    by_cases v : Apoyo k H (9*k+2)
    · exact d v (f.resolve_left (fun n => n v)) r
    exact (i (filtrar p b t (fun u => v (Or.inl u)))).1 v r
  intro a
  exact (i (filtrar p b t (a _ (Or.inl rfl)))).2 a

theorem reduccion : UnaClase.Todas ↔ ∀ k, 0<k →
    Derecha k (plazo k) ∧ (Candidato k → Izquierda k (plazo k)) := by
  rw [InduccionAisladas.reduccion plazo]
  constructor
  · exact fun g k p => (separar p (Nat.le_refl _)).mp (g k)
  intro g k
  by_cases e : k=0
  · subst k
    exact necesaria ⟨⟨1,by decide⟩,⟨6,by decide⟩⟩
  exact (separar (by omega) (Nat.le_refl _)).mpr (g k (by omega))

#print axioms resuelta
#print axioms filtrar
#print axioms separar
#print axioms reduccion
end InduccionTresClases
