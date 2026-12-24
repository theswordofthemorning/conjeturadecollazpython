import CodexBAvocetasUnaParejaEnLugarDeDos

/- Codex B · R1174 · Avocetas. Para copiar una firma en un índice impar del piso siguiente se puede usar cualquier comienzo favorable. Hay una posibilidad adicional a partir de una plantilla de siete bits. -/
namespace CodexBAvocetasUnaFirmaConIndiceImpar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasElPrimerParAntesDeUnImpar (Buena)
open CodexBAvocetasElCatalogoDeLasSieteFirmas (Borde)
open CodexBAvocetasLosDosExtremosDeUnaFirma (U V fin mitad)
open CodexBAvocetasLasSieteFirmas (exacto ocurre)
open CodexBAvocetasElBitQueSeAnade (nulo agrega)
open CodexBAvocetasLasDosOperacionesDelBorde (impar_final par_final)
open CodexBAvocetasUnImparCadaDosPisos (primero)
open CodexBAvocetasLasDocePosiciones (Posicion derecha centro)
open CodexBAvocetasUnBordeNoTieneVecina (recorta)
open CodexBAvocetasLasDosColumnasGemelas (Reproduce)
open CodexBAvocetasLaParejaDeLaMismaFirma (genera mismo)
open CodexBAvocetasCincoNivelesDeMargen (eleva)
open CodexBAvocetasQueParidadPermiteLaLlegada (completa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U₀ V₀ W X Y Z : ℕ}

def Impar (d w y : ℕ) := ∃i, Firma d i w y ∧ i%2=1

theorem impar (h : Reproduce d i j) (a : Firma d i w y) (l : j<2^(d+1)) :
    Firma (d+1) j w y :=
  CodexBAvocetasLaParejaDeLaMismaFirma.traduce a l (fun p _=>h p)

theorem copia (a : Firma d i w y) (h : Buena d w y) : Impar (d+1) w y := by
  obtain ⟨t,_,v,_,r⟩ := genera a h
  exact ⟨2*t+1,impar r a (by rw [pow_succ];omega),by omega⟩

theorem suma (f : Firma d i w (U w)) :
    Firma (d+1) (i+2^d) (w+1) (U (w+1)) := by
  have h := agrega f (le_refl 1)
  have l := fin w
  have s := fin (w+1)
  rw [pow_succ] at s
  have e : (U w+3^w)%2=1 := by omega
  have g : T (U w+3^w)=U (w+1) := Salidas.paso _ (.inr ⟨e,by omega⟩)
  rwa [mul_one,mul_one,e,g] at h

theorem quince (v : 2≤w) :
    Firma (w+5) (2^(w+5)-15) w (U w) := by
  induction w, v using Nat.le_induction with
  | base =>
    constructor
    · decide
    · decide +kernel
    · decide +kernel
  | succ w h ih =>
    have a : 2^7≤2^(w+5) := Nat.pow_le_pow_right (by decide) (by omega)
    have t := suma ih
    rw [show w+1+5=w+5+1 by omega,pow_succ]
    rw [show 2^(w+5)*2-15=2^(w+5)-15+2^(w+5) by omega]
    exact t

theorem alta (v : 2≤w) : Impar (w+5) w (U w) ∧ Impar (w+5+1) w (V w) := by
  have a : 2^7≤2^(w+5) := Nat.pow_le_pow_right (by decide) (by omega)
  have l : 2 ∣ 2^(w+5) := pow_one 2 ▸ pow_dvd_pow 2 (by omega : 1≤w+5)
  have p : (2^(w+5)-15)%2=1 := by omega
  exact ⟨⟨_,quince v,p⟩,⟨_,par_final.mpr (quince v),p⟩⟩

end CodexBAvocetasUnaFirmaConIndiceImpar
#print axioms CodexBAvocetasUnaFirmaConIndiceImpar.impar
#print axioms CodexBAvocetasUnaFirmaConIndiceImpar.copia
#print axioms CodexBAvocetasUnaFirmaConIndiceImpar.suma
#print axioms CodexBAvocetasUnaFirmaConIndiceImpar.quince
#print axioms CodexBAvocetasUnaFirmaConIndiceImpar.alta
