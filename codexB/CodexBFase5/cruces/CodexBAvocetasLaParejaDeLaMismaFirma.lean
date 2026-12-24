import CodexBAvocetasLasDosColumnasGemelas

/- Codex B · R1020 · Avocetas. La réplica exacta en dos columnas adyacentes equivale a tener un comienzo favorable en la firma. Basta exigir igualdad en los prefijos cero y uno. -/
namespace CodexBAvocetasLaParejaDeLaMismaFirma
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

def Dos (d i j : ℕ) := ∀ p<2, iterar (d+1) (j+2^(d+1)*p)=iterar d (i+2^d*p)

def Vecinas (d i : ℕ) := ∃ j, 0<j ∧ j+1<2^(d+1) ∧ Dos d i j ∧ Dos d i (j+1)
def Dobles (d i : ℕ) := ∃ t, 0<t ∧ t<2^d ∧ Reproduce d i (2*t) ∧ Reproduce d i (2*t+1)

theorem traduce (f : Firma d i w y) (e : j<2^(d+1)) (g : Dos d i j) :
    Firma (d+1) j w y := by
  have a := g 0 (by decide)
  have b := g 1 (by decide)
  rw [mul_zero,mul_zero,add_zero,add_zero,f.valor] at a
  rw [(alzar ..).1,(alzar d ..).1,f.cuenta,f.valor,a,mul_one,mul_one] at b
  exact ⟨e,Nat.pow_right_injective (by decide : 2≤3) (Nat.add_left_cancel b),a⟩

theorem mismo (f : Firma d i w y) (g : Firma d j w y) (p : ℕ) :
    iterar d (j+2^d*p)=iterar d (i+2^d*p) := by
  rw [(alzar ..).1,(alzar d i ..).1,g.cuenta,f.cuenta,g.valor,f.valor]

theorem genera (f : Firma d i w y) (h : Buena d w y) : Dobles d i := by
  obtain ⟨t,g,u⟩ := h
  have p : 0<t := by
    by_contra! l
    have q := CodexBAvocetasQueParidadPermiteLaLlegada.extremos (show Buena d w y from ⟨t,g,u⟩)
    have b := g.cuenta
    rw [show t=0 by omega,(CodexBAvocetasLasSieteFirmas.ceros d).cuenta] at b
    omega
  exact ⟨t,p,g.bajo,fun r=>(par d t r).trans (mismo f g r),
    fun r=>(impar_copia u r).trans (mismo f g r)⟩

theorem vecinas (h : Dobles d i) : Vecinas d i := by
  obtain ⟨t,p,l,a,b⟩ := h
  exact ⟨2*t,by omega,by rw [pow_succ];omega,fun r _=>a r,fun r _=>b r⟩

theorem identifica (f : Firma d i w y) (p : 0 < i) (h : Vecinas d i) : Buena d w y := by
  obtain ⟨j,_,l,u,v⟩ := h
  have a : 1≤w := by
    by_contra! r
    have b := nulo (show Firma d i 0 y from (show w=0 by omega) ▸ f)
    omega
  by_contra q
  exact consecutivas ((exacto f a).mp q) (traduce f (by omega) u) (traduce f l v)

theorem equivalentes (f : Firma d i w y) (p : 0 < i) :
    (Buena d w y ↔ Dobles d i) ∧ (Dobles d i ↔ Vecinas d i) :=
  ⟨⟨genera f,fun t=>identifica f p (vecinas t)⟩,⟨vecinas,fun t=>genera f (identifica f p t)⟩⟩

end CodexBAvocetasLaParejaDeLaMismaFirma
#print axioms CodexBAvocetasLaParejaDeLaMismaFirma.traduce
#print axioms CodexBAvocetasLaParejaDeLaMismaFirma.mismo
#print axioms CodexBAvocetasLaParejaDeLaMismaFirma.genera
#print axioms CodexBAvocetasLaParejaDeLaMismaFirma.vecinas
#print axioms CodexBAvocetasLaParejaDeLaMismaFirma.identifica
#print axioms CodexBAvocetasLaParejaDeLaMismaFirma.equivalentes
