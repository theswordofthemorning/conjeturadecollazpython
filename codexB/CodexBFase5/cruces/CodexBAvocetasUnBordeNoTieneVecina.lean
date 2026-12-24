import CodexBAvocetasUnSoloVecinoImpar

/- Codex B · R1018 · Avocetas. La única posibilidad impar a distancia quince queda entre huecos de las posibles posiciones pares. No hay pareja consecutiva de la misma firma. -/
namespace CodexBAvocetasUnBordeNoTieneVecina
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasElPrimerParAntesDeUnImpar (Inicio Favorable Buena alarga inicio conserva rompe todos)
open CodexBAvocetasLosDosExtremosDeUnaFirma (U V fin mitad par non extiende divide cambia vacia llena inicial)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres nueve unidad extremos termina completa)
open CodexBAvocetasCuatroParesNoAlcanzan (cuatro ultimo anteultimo nunca)
open CodexBAvocetasElBitQueSeAnade (nulo agrega quita alto)
open CodexBAvocetasLasDosOperacionesDelBorde (impar_final par_final)
open CodexBAvocetasElCatalogoDeLasSieteFirmas (Borde)
open CodexBAvocetasLasSieteFirmas (exacto)
open CodexBAvocetasLasDocePosiciones (Posicion derecha centro)
open CodexBAvocetasUnSoloVecinoImpar (uno vecino)

theorem distinta (v : 1≤w) (c : w=1 ∨ k<3) (f : Firma (w+2*k) i w (U w))
    (g : Firma (w+2*k+1) j w (U w)) (e : j+1=2*i ∨ 2*i+1=j) : False := by
  have p : j%2=1 := by omega
  rcases c with rfl|c
  · exact uno g p
  have b := (derecha v (.inr c)).mp f
  obtain ⟨r,l,a⟩ := b
  obtain ⟨rfl,z⟩ := vecino c g p
  rw [pow_succ] at z
  interval_cases r <;> norm_num at a <;> omega

theorem impide (h : Borde d w y) (f : Firma d i w y)
    (g : Firma (d+1) j w y) (e : j+1=2*i ∨ 2*i+1=j) : False := by
  obtain ⟨v,k,c,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact distinta v c f g e
  exact distinta v c (par_final.mp f) (par_final.mp g) e

theorem recorta (h : Firma (d+1) (2*i) w y) : Firma d i w y := by
  have l := h.bajo
  rw [pow_succ'] at l
  have e : T (2*i)=i := Salidas.paso _ (.inl rfl)
  have a := h.cuenta
  have b := h.valor
  rw [peso,e,show 2*i%2=0 by omega,zero_add] at a
  rw [iterar,e] at b
  exact ⟨by omega,a,b⟩

theorem consecutivas (h : Borde d w y) (f : Firma (d+1) i w y)
    (g : Firma (d+1) (i+1) w y) : False := by
  rcases Nat.mod_two_eq_zero_or_one i with p|p
  · have r : Firma (d+1) (2*(i/2)) w y := by rwa [show 2*(i/2)=i by omega]
    exact impide h (recorta r) g (by omega)
  have r : Firma (d+1) (2*((i+1)/2)) w y := by rwa [show 2*((i+1)/2)=i+1 by omega]
  exact impide h (recorta r) f (by omega)

end CodexBAvocetasUnBordeNoTieneVecina
#print axioms CodexBAvocetasUnBordeNoTieneVecina.distinta
#print axioms CodexBAvocetasUnBordeNoTieneVecina.impide
#print axioms CodexBAvocetasUnBordeNoTieneVecina.recorta
#print axioms CodexBAvocetasUnBordeNoTieneVecina.consecutivas
