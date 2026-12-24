import CodexBAvocetasDeUnaParejaATodoElPiso

/- Codex B · R1025 · Avocetas. Para un peso fijo, basta una altura con una racha por unidad. Las alturas mayores se obtienen añadiendo ceros. -/
namespace CodexBAvocetasUnaAlturaDeSemillas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasLosDosExtremosDeUnaFirma (par non)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
variable {H W L M C : ℕ}

def Racha (d w y L : ℕ) :=
  ∃ t, 0<t ∧ ∀ j≤L, Firma d (t+j) w y

def Semillas (L W H : ℕ) :=
  ∀ y, y%3≠0 → y<3^W → Racha H W y L

theorem prepara (h : Franja d w y L t) : Racha d w y L := by
  obtain ⟨p,b,f⟩ := h
  refine ⟨t,p,fun j l=>?_⟩
  have g := f j l 0
  simp only [mul_zero,zero_add] at g
  exact ⟨by omega,g.2,g.1⟩

theorem anade (h : Racha d w y L) (p : Paso w y b z) : Racha (d+1) (w+b) z L := by
  obtain ⟨t,v,f⟩ := h
  obtain ⟨j,l,r,s⟩ := p
  refine ⟨t+2^d*j,by omega,fun i u=>?_⟩
  have e := CodexBAvocetasElBitQueSeAnade.agrega (f i u) l
  rw [r,s] at e
  rwa [show t+2^d*j+i=t+i+2^d*j by omega]

theorem anterior (v : 1≤W) (p : y%3≠0) (e : y<3^W) :
    ∃ x, x%3≠0 ∧ x<3^W ∧ Paso W x 0 y := by
  have t := tres v
  by_cases a : 2*y<3^W
  · exact ⟨2*y,by omega,a,(par ..).mpr (.inl rfl)⟩
  exact ⟨2*y-3^W,by omega,by omega,(par ..).mpr (.inr (by omega))⟩

theorem todas (v : 1≤W) (h : Semillas L W H) (p : H≤d) : Semillas L W d := by
  induction d, p using Nat.le_induction with
  | base => exact h
  | succ d _ ih =>
    intro y e b
    obtain ⟨x,u,l,f⟩ := anterior v e b
    exact anade (ih x u l) f

theorem existen (L : ℕ) : ∃ W≥2, ∃ H, Semillas L W H ∧ Semillas L (W+1) H := by
  obtain ⟨W,h⟩ := franjas L
  obtain ⟨A,g⟩ := h (W+2) (by omega)
  obtain ⟨B,r⟩ := h (W+2+1) (by omega)
  refine ⟨W+2,by omega,max A B,?_,?_⟩
  · intro y p l
    obtain ⟨t,m⟩ := g (max A B) (by omega) y p l
    exact prepara m
  intro y p l
  obtain ⟨t,m⟩ := r (max A B) (by omega) y p l
  exact prepara m

end CodexBAvocetasUnaAlturaDeSemillas
#print axioms CodexBAvocetasUnaAlturaDeSemillas.prepara
#print axioms CodexBAvocetasUnaAlturaDeSemillas.anade
#print axioms CodexBAvocetasUnaAlturaDeSemillas.anterior
#print axioms CodexBAvocetasUnaAlturaDeSemillas.todas
#print axioms CodexBAvocetasUnaAlturaDeSemillas.existen
