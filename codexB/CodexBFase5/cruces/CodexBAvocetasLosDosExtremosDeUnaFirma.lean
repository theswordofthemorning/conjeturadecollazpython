import CodexBAvocetasElPrimerParAntesDeUnImpar

/- Codex B · R1003 · Avocetas. Los únicos destinos que harán falta para describir las excepciones son el último y su mitad. Dos pares tras los unos equivalen a cerrar la V anterior por un impar. -/
namespace CodexBAvocetasLosDosExtremosDeUnaFirma
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasElPrimerParAntesDeUnImpar (Inicio Favorable Buena alarga inicio conserva rompe todos)

def U (w : ℕ) := 3^w-1
def V (w : ℕ) := U w/2

theorem fin (w : ℕ) : U w+1=3^w := by
  have p : 0<3^w := by positivity
  exact Nat.sub_add_cancel p
theorem mitad (w : ℕ) : 2*V w+1=3^w := by
  have p : 0<3^w := by positivity
  unfold V U
  have := impar w
  omega

theorem par (w y z : ℕ) : Paso w y 0 z ↔ 2*z=y ∨ 2*z=y+3^w := by
  constructor
  · rintro ⟨j,t,p,q⟩
    rw [T,ite_eq_left p] at q
    interval_cases j <;> simp only [mul_zero,mul_one] at p q <;> omega
  rintro (g|g)
  · exact ⟨0,by decide,by simp only [mul_zero];omega,by simp only [mul_zero];exact Salidas.paso z (.inl (by omega))⟩
  exact ⟨1,le_rfl,by rw [mul_one];omega,by rw [mul_one];exact Salidas.paso z (.inl (by omega))⟩

theorem non (w y z : ℕ) :
    Paso w y 1 z ↔ 2*z=3*y+1 ∨ 2*z=3*(y+3^w)+1 := by
  constructor
  · rintro ⟨j,t,p,q⟩
    rw [T,ite_eq_right (by omega)] at q
    interval_cases j <;> simp only [mul_zero,mul_one] at p q <;> omega
  rintro (g|g)
  · exact ⟨0,by decide,by simp only [mul_zero];omega,by simp only [mul_zero];exact Salidas.paso z (.inr ⟨by omega,by omega⟩)⟩
  exact ⟨1,le_rfl,by rw [mul_one];omega,by rw [mul_one];exact Salidas.paso z (.inr ⟨by omega,by omega⟩)⟩

theorem extiende (w : ℕ) : Paso w (U w) 1 (U (w+1)) := by
  apply (non ..).mpr
  right
  have a := fin (w+1)
  have b := fin w
  rw [pow_succ] at a
  omega

theorem divide (w : ℕ) : Paso w (U w) 0 (V w) := by
  exact (par ..).mpr (.inl (by have := fin w;have := mitad w;omega))

theorem cambia (w z : ℕ) :
    Paso (w+1) (V (w+1)) 0 z ↔ Paso w (V w) 1 z := by
  have a := mitad (w+1)
  have b := mitad w
  rw [pow_succ] at a
  rw [par,non,pow_succ]
  omega

theorem vacia : Firma 0 0 0 (U 0) := by
  constructor <;> simp [peso,iterar,U]

theorem llena (w : ℕ) : ∃ i, Firma w i w (U w) := by
  induction w with
  | zero => exact ⟨0,vacia⟩
  | succ w ih =>
    obtain ⟨i,f⟩ := ih
    obtain ⟨j,_,g⟩ := sube f (extiende w)
    exact ⟨_,g⟩

theorem inicial (p : Paso w (V w) 1 z) : Buena (w+2) (w+1) z := by
  obtain ⟨i,h⟩ := llena w
  exact todos h (divide w) p

end CodexBAvocetasLosDosExtremosDeUnaFirma
#print axioms CodexBAvocetasLosDosExtremosDeUnaFirma.fin
#print axioms CodexBAvocetasLosDosExtremosDeUnaFirma.mitad
#print axioms CodexBAvocetasLosDosExtremosDeUnaFirma.par
#print axioms CodexBAvocetasLosDosExtremosDeUnaFirma.non
#print axioms CodexBAvocetasLosDosExtremosDeUnaFirma.extiende
#print axioms CodexBAvocetasLosDosExtremosDeUnaFirma.divide
#print axioms CodexBAvocetasLosDosExtremosDeUnaFirma.cambia
#print axioms CodexBAvocetasLosDosExtremosDeUnaFirma.vacia
#print axioms CodexBAvocetasLosDosExtremosDeUnaFirma.llena
#print axioms CodexBAvocetasLosDosExtremosDeUnaFirma.inicial
