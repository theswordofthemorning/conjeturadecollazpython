import CodexBAvocetasElCatalogoExactoDeFracciones

/- Codex B · R945 · Avocetas. Una fila que procede del atajo cumple tanto h(2r)=h(3r) como h(8r+5)=h(3r+2). Para confrontar las reglas se trabaja también con filas abstractas que sólo se someten a la primera ley. -/
namespace CodexBAvocetasUnaSegundaLeyDeLaFila
open CodexBAvocetasUnaFilaConDosEscalas (h identidad primera)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasLaEleccionDeCincoBits (potencia)
variable {f g : Fila} {K x y r i j k n m D : ℕ}

def Primera (g : Fila) := ∀ x>0, g (2*x)=g (3*x)
def Segunda (g : Fila) := ∀ x, g (8*x+5)=g (3*x+2)
def Prefijo (K : ℕ) (g : Fila) := ∀ x, 0<x → x≤K → g x=true

theorem otra (u : Respeta f) (k : ℕ) : h f (8*k+5)=h f (3*k+2) := by
  have b : f (6*(8*k+5)-1)=f (4*(6*(3*k+2)-1)) := by
    rw [impar u (by omega : (6*(8*k+5)-1)%2=1)]
    congr 1
    omega
  unfold h
  exact b.trans (CodexBAvocetasReducirTodoElPeriodo.doble u 2 _)

theorem reales (u : Respeta f) : Primera (h f) ∧ Segunda (h f) :=
  ⟨fun _ p=>identidad u p,otra u⟩

theorem mueve (s : Segunda g) (p : x%3=2) : g ((8*x-1)/3)=g x := by
  have b := s (x/3)
  rwa [show 8*(x/3)+5=(8*x-1)/3 by omega,show 3*(x/3)+2=x by omega] at b

def Fijo (g : Fila) (x : ℕ) := x%2=1 ∧ ∃ H, ∀ w≥H, x<2*3^w ∧ g x≠g (x+3^w)
def Central (g : Fila) := ∃ H, ∀ w≥H, g (3^w)≠g (2*3^w)

theorem consecutivas (p : Primera g) (w : ℕ) : g (2*3^w)=g (3^(w+1)) := by
  rw [pow_succ']
  exact p _ (by positivity)

end CodexBAvocetasUnaSegundaLeyDeLaFila
#print axioms CodexBAvocetasUnaSegundaLeyDeLaFila.otra
#print axioms CodexBAvocetasUnaSegundaLeyDeLaFila.reales
#print axioms CodexBAvocetasUnaSegundaLeyDeLaFila.mueve
#print axioms CodexBAvocetasUnaSegundaLeyDeLaFila.consecutivas
