import CodexBAvocetasUnaReglaInicialEnCadaSucesionDeTraslaciones

/- Codex B · R2124 · Avocetas. La repetición exacta de todo el plano
a lo largo de una progresión exige una regla en la primera fila.
Con el extremo binario y el rectángulo decidido también basta. -/
namespace CodexBAvocetasCuandoEsPosibleRepetirElPlanoEntero
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Todos unica_todos)
open CodexBAvocetasCopiasDeTodoElPlanoDesdeUnRectangulo (Mismo Veredicto plano)
open CodexBAvocetasUnaReglaInicialEnCadaSucesionDeTraslaciones (alcanzable)

def Repite (x : ℕ) := ∃M>0,∀s J U,16≤J → 2≤U → Mismo x (x+M*s) J U

variable {x F V M : ℕ}

theorem necesaria (o : x%2=1) (r : Repite x) : ∃U≥2,Unica x 16 U := by
  obtain ⟨_,p,f⟩ := r
  obtain ⟨U,t,s,_,g⟩ := alcanzable (D:=16) (by decide) o p 2
  exact ⟨U,t,(f s 16 U le_rfl t).1.mp (unica_todos g)⟩

theorem cambia (o : x%2=1) (a : ∀U≥2,¬Todos x 16 U) (p : 0<M) :
    ∃U≥2,∃s>0,Todos (x+M*s) 16 U ∧ ¬Todos x 16 U := by
  obtain ⟨U,l,s,t,g⟩ := alcanzable (D:=16) (by decide) o p 2
  exact ⟨U,l,s,t,unica_todos g,a U l⟩

theorem suficiente (prof : 16≤F)
    (fin : Unica x F 2) (inicio : Unica x 16 V)
    (datos : ∀J U,16≤J → 2≤U → J≤F → U≤V → Veredicto x J U) :
    Repite x :=
  ⟨modulo F V,by unfold modulo;positivity,fun s J U a l=>
    plano a l prof fin inicio (datos J U a l) s⟩

end CodexBAvocetasCuandoEsPosibleRepetirElPlanoEntero
#print axioms CodexBAvocetasCuandoEsPosibleRepetirElPlanoEntero.necesaria
#print axioms CodexBAvocetasCuandoEsPosibleRepetirElPlanoEntero.cambia
#print axioms CodexBAvocetasCuandoEsPosibleRepetirElPlanoEntero.suficiente
