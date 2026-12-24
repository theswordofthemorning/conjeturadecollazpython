import CodexBAvocetasUnBordeNoTieneVecina

/- Codex B · R1019 · Avocetas. Cada comienzo favorable da dos columnas vecinas con las mismas llegadas que la original, un paso más tarde y para todo prefijo. -/
namespace CodexBAvocetasLasDosColumnasGemelas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasElPrimerParAntesDeUnImpar (Inicio Favorable Buena alarga inicio conserva rompe todos)
open CodexBAvocetasElCatalogoDeLasSieteFirmas (Borde)
open CodexBAvocetasLasSieteFirmas (exacto impide)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnBordeNoTieneVecina (consecutivas)

theorem cadena (h : peso a i=a) : iterar a (2*i+1)=2*iterar a i+1 := by
  induction a generalizing i with
  | zero => simp [iterar]
  | succ a ih =>
    have p := pocos a (T i)
    rw [peso] at h
    have b : i%2=1 := by omega
    have g : T (2*i+1)=2*T i+1 := by
      rw [T,T,ite_eq_right (by omega),ite_eq_right (by omega)]
      omega
    rw [iterar,iterar,g,ih (by omega)]

theorem tres (p : i%4=2) : iterar 3 (2*i+1)=iterar 2 i := by
  have a : T (2*i+1)=3*i+2 := Salidas.paso _ (.inr ⟨by omega,by omega⟩)
  have b : T (3*i+2)=3*(i/2)+1 := Salidas.paso _ (.inl (by omega))
  have c : T i=i/2 := Salidas.paso _ (.inl (by omega))
  have d : T (3*(i/2)+1)=(3*(i/2)+1)/2 := Salidas.paso _ (.inl (by omega))
  have e : T (i/2)=(3*(i/2)+1)/2 := Salidas.paso _ (.inr ⟨by omega,by omega⟩)
  simp only [iterar,a,b,c,d,e]

theorem cita (h : Inicio a i) :
    iterar (a+3) (2*i+1)=iterar (a+2) i := by
  rw [sumar,sumar a 2,cadena h.1,tres h.2]

theorem copia (h : Favorable d i) : iterar (d+1) (2*i+1)=iterar d i := by
  obtain ⟨a,l,g⟩ := h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show a+2+t+1=a+3+t by omega,sumar,sumar (a+2),cita g]

def Reproduce (d i j : ℕ) :=
  ∀ p, iterar (d+1) (j+2^(d+1)*p)=iterar d (i+2^d*p)

theorem par (d i : ℕ) : Reproduce d i (2*i) := by
  intro p
  rw [pow_succ',mul_assoc,←mul_add,iterar,Salidas.paso (i+2^d*p) (.inl rfl)]

theorem impar_copia (h : Favorable d i) : Reproduce d i (2*i+1) := by
  intro p
  obtain ⟨a,l,g⟩ := h
  rw [pow_succ',mul_assoc,show 2*i+1+2*(2^d*p)=2*(i+2^d*p)+1 by omega]
  exact copia ⟨a,l,(alarga l i p).mpr g⟩

end CodexBAvocetasLasDosColumnasGemelas
#print axioms CodexBAvocetasLasDosColumnasGemelas.cadena
#print axioms CodexBAvocetasLasDosColumnasGemelas.tres
#print axioms CodexBAvocetasLasDosColumnasGemelas.cita
#print axioms CodexBAvocetasLasDosColumnasGemelas.copia
#print axioms CodexBAvocetasLasDosColumnasGemelas.par
#print axioms CodexBAvocetasLasDosColumnasGemelas.impar_copia
