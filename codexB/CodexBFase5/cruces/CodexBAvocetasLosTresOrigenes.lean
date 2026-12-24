import CodexBAvocetasElFiltroDelDeterminante

/- Codex B · R785 · Avocetas. Se comprueban los tres orígenes de los dos encuentros. Cada origen adicional tendría que usar el tiempo cero en una de las parejas. -/
namespace CodexBAvocetasLosTresOrigenes
open Salidas (iterar T)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasCuatroEnProgresion (Cuatro)
open CodexBAvocetasUnSoloEmparejamientoLocal (Par Dos fila)
open CodexBAvocetasElRelojMasTemprano (avanza Temprana paso)
open CodexBAvocetasElPesoDeLasDosParejas (ancho limite cambia siguiente)
open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasCertificado (toca lectura)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Origen (K w x : ℕ) := Destino K w x ∧
  (K=0 ∨ ¬Destino (K-1) (w+x%2) (T x))
def Tres (K w x : ℕ) := (K=0 ∧ w=0 ∧ x=1) ∨ (K=1 ∧ w=0 ∧ x=4) ∨ (K=2 ∧ w=2 ∧ x=152)

variable {K w x : ℕ}

theorem conocidos : Origen 0 0 1 ∧ Origen 1 0 4 ∧ Origen 2 2 152 := by
  simp only [Origen,Destino,Dos,Par,←lectura]
  decide +kernel

theorem tres (h : Tres K w x) : Origen K w x := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact conocidos.1
  · exact conocidos.2.1
  exact conocidos.2.2

theorem unico (e : Origen 0 w x) : Tres 0 w x := by
  obtain ⟨_,l,b,h⟩ := e.1
  have c : ancho 0 w%9=0 := by unfold ancho;rw [pow_zero,one_mul];omega
  obtain ⟨u,v⟩ := (CodexBAvocetasUnSoloEmparejamientoLocal.unico l b c).mp h
  refine Or.inl ⟨rfl,?_,u⟩
  cases w with
  | zero => rfl
  | succ w => rw [ancho,pow_zero,one_mul,pow_succ] at v;omega

theorem unidad (u : x%3≠0) : T x%3≠0 := by unfold T;split <;> omega

theorem temprana (l : Origen (K+1) w x) : Temprana (K+1+4) (fila x (ancho (K+1) w)) := by
  obtain ⟨⟨u,b,r,e⟩,t⟩ := l
  rw [show K+1+4=K+4+1 by omega] at e ⊢
  rcases paso e with h|h
  · exact h
  rw [cambia] at h
  obtain ⟨a,c⟩ := siguiente b r
  exact False.elim ((t.resolve_left (by omega)) ⟨unidad u,a,c,h⟩)

end CodexBAvocetasLosTresOrigenes
#print axioms CodexBAvocetasLosTresOrigenes.conocidos
#print axioms CodexBAvocetasLosTresOrigenes.tres
#print axioms CodexBAvocetasLosTresOrigenes.unico
#print axioms CodexBAvocetasLosTresOrigenes.unidad
#print axioms CodexBAvocetasLosTresOrigenes.temprana
