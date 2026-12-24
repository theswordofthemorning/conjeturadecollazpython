import CodexBAvocetasLaParejaDeLaMismaFirma

/- Codex B · R1021 · Avocetas. Todo peso al menos dos se vuelve favorable tras añadir cinco ceros al comienzo. Ningún margen menor sirve para todas las firmas. -/
namespace CodexBAvocetasCincoNivelesDeMargen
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
open CodexBAvocetasLasDosColumnasGemelas (Reproduce par impar_copia)
open CodexBAvocetasLaParejaDeLaMismaFirma (Dos Dobles Vecinas genera equivalentes vecinas traduce)
open CodexBAvocetasLosDosExtremosDeUnaFirma (U V fin mitad)
open CodexBAvocetasQueParidadPermiteLaLlegada (completa)
open CodexBAvocetasLasSieteFirmas (existe)

theorem ceros (k x : ℕ) : iterar k (2^k*x)=x ∧ peso k (2^k*x)=0 := by
  induction k with
  | zero => simp [iterar,peso]
  | succ k ih =>
    rw [pow_succ',mul_assoc,peso,iterar,Salidas.paso (2^k*x) (.inl rfl),ih.2,ih.1]
    omega

theorem eleva (f : Firma d i w y) (k : ℕ) : Firma (d+k) (2^k*i) w y := by
  induction k with
  | zero => simpa using f
  | succ k ih =>
    have l := ih.bajo
    rw [Nat.add_succ,pow_succ',mul_assoc]
    constructor
    · rw [pow_succ'];omega
    · rw [peso,Salidas.paso (2^k*i) (.inl rfl),ih.cuenta];omega
    rw [iterar,Salidas.paso (2^k*i) (.inl rfl),ih.valor]

theorem cinco (f : Firma d i w y) (v : 2≤w) : Buena (d+5) w y := by
  have a := ancho f
  by_contra h
  obtain ⟨_,k,t,⟨e,_⟩|⟨e,rfl⟩⟩ := (exacto (eleva f 5) (by omega)).mp h
  · omega
  have q : d=w := by omega
  subst d
  have s := completa f
  have m := fin w
  have n := mitad w
  have b : 3^2≤3^w := Nat.pow_le_pow_right (by decide) v
  norm_num at b
  omega

theorem justa (b : n<5) (v : 2≤w) :
    ∃ d i, Firma d i w (U w) ∧ ¬Buena (d+n) w (U w) := by
  obtain ⟨i,t⟩ := CodexBAvocetasLosDosExtremosDeUnaFirma.llena w
  have c := eleva t (n%2)
  refine ⟨_,_,c,impide ⟨by omega,(n+1)/2,.inr (by omega),.inl ⟨by omega,rfl⟩⟩⟩

def Imagen (d i j : ℕ) := ∀ p, iterar (d+6) (j+2^(d+6)*p)=iterar d (i+2^d*p)

theorem reproduce (f : Firma d i w y) (v : 2≤w) :
    ∃ j, 0<j ∧ j+1<2^(d+6) ∧ Imagen d i j ∧ Imagen d i (j+1) := by
  obtain ⟨t,p,l,a,b⟩ := genera (eleva f 5) (cinco f v)
  have h (k : ℕ) (g : Reproduce (d+5) (2^5*i) k) : Imagen d i k := by
    intro r
    rw [show d+6=d+5+1 by omega,g]
    rw [pow_add,mul_comm (2^d),mul_assoc,←mul_add,add_comm d 5,sumar,(ceros ..).1]
  exact ⟨2*t,by omega,by rw [show d+6=d+5+1 by omega,pow_succ];omega,h _ a,h _ b⟩

end CodexBAvocetasCincoNivelesDeMargen
#print axioms CodexBAvocetasCincoNivelesDeMargen.ceros
#print axioms CodexBAvocetasCincoNivelesDeMargen.eleva
#print axioms CodexBAvocetasCincoNivelesDeMargen.cinco
#print axioms CodexBAvocetasCincoNivelesDeMargen.justa
#print axioms CodexBAvocetasCincoNivelesDeMargen.reproduce
