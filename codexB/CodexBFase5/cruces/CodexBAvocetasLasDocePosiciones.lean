import CodexBAvocetasUnImparCadaDosPisos

/- Codex B · R1012 · Avocetas. Las firmas superiores sin inicio favorable sólo pueden aparecer a seis distancias del extremo o del medio. -/
namespace CodexBAvocetasLasDocePosiciones
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasElPrimerParAntesDeUnImpar (Inicio Favorable Buena alarga inicio conserva rompe todos)
open CodexBAvocetasLosDosExtremosDeUnaFirma (U V fin mitad par non extiende divide cambia vacia llena inicial)
open CodexBAvocetasLosComienzosQueSeReordenan (vuelve solo fila intermedio siguiente seis)
open CodexBAvocetasElCatalogoDeLasSieteFirmas (Borde Lista clasifica)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres nueve unidad extremos termina completa)
open CodexBAvocetasCuatroParesNoAlcanzan (cuatro ultimo anteultimo nunca)
open CodexBAvocetasLasSieteFirmas (bajo impide exacto ceros existe ocurre)
open CodexBAvocetasElBitQueSeAnade (nulo agrega quita alto)
open CodexBAvocetasLasDosOperacionesDelBorde (impar_final par_final)
open CodexBAvocetasUnImparCadaDosPisos (Bajo unico cuadrado)

def Posicion (d k i : ℕ) := ∃ r≤k, 3*i+2*4^k+4^r=3*2^d

theorem una (k i : ℕ) : Posicion (1+2*k) k i ↔ Bajo k i := by
  unfold Posicion Bajo
  rw [pow_succ, pow_add 2 1,cuadrado]
  apply exists_congr
  intro r
  rw [pow_one]
  omega

theorem salto (e : 2*k≤d) (i : ℕ) :
    Posicion (d+1) k i ↔ ∃ j, Posicion d k j ∧ i=j+2^d := by
  constructor
  · rintro ⟨r,l,p⟩
    have a : 4^r≤4^k := Nat.pow_le_pow_right (by decide) l
    have b : 4^k≤2^d := by rw [←cuadrado];exact Nat.pow_le_pow_right (by decide) e
    rw [pow_succ] at p
    exact ⟨i-2^d,⟨r,l,by omega⟩,by omega⟩
  rintro ⟨j,⟨r,l,p⟩,rfl⟩
  exact ⟨r,l,by rw [pow_succ];omega⟩

theorem derecha (v : 1≤w) (c : w=1 ∨ k<3) :
    Firma (w+2*k) i w (U w) ↔ Posicion (w+2*k) k i := by
  induction w, v using Nat.le_induction generalizing i with
  | base =>
    rw [una,show 1+2*k=2*k+1 by omega,unico]
  | succ n l ih =>
    rw [show n+1+2*k=n+2*k+1 by omega,impar_final l (by omega),salto (by omega)]
    apply exists_congr
    intro j
    rw [ih (by omega)]

theorem centro (v : 1≤w) (c : w=1 ∨ k<3) :
    Firma (w+2*k+1) i w (V w) ↔ Posicion (w+2*k) k i :=
  par_final.trans (derecha v c)

def Seis (n i : ℕ) :=
  i+1=n ∨ i+3=n ∨ i+4=n ∨ i+11=n ∨ i+12=n ∨ i+16=n

theorem distancias (d i : ℕ) : (∃ k<3, Posicion d k i) ↔ Seis (2^d) i := by
  unfold Posicion Seis
  constructor
  · rintro ⟨k,t,r,l,h⟩
    interval_cases k <;> interval_cases r <;> norm_num at h <;> omega
  intro h
  rcases h with e|e|e|e|e|e
  · exact ⟨0,by decide,0,le_rfl,by norm_num;omega⟩
  · exact ⟨1,by decide,0,by decide,by norm_num;omega⟩
  · exact ⟨1,by decide,1,le_rfl,by norm_num;omega⟩
  · exact ⟨2,by decide,0,by decide,by norm_num;omega⟩
  · exact ⟨2,by decide,1,by decide,by norm_num;omega⟩
  exact ⟨2,by decide,2,le_rfl,by norm_num;omega⟩

end CodexBAvocetasLasDocePosiciones
#print axioms CodexBAvocetasLasDocePosiciones.una
#print axioms CodexBAvocetasLasDocePosiciones.salto
#print axioms CodexBAvocetasLasDocePosiciones.derecha
#print axioms CodexBAvocetasLasDocePosiciones.centro
#print axioms CodexBAvocetasLasDocePosiciones.distancias
