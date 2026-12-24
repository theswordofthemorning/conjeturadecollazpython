import CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos

/- Codex B · R1287 · Avocetas. Cada salida de peso w a altura d se conserva como resto de un récord en altura no mayor que d más dos veces el número de pares. -/
namespace CodexBAvocetasTodoRestoAlcanzaUnRecord
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso elige sube limite)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil estreno)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Pendiente Reducida)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen inicio crece recorta_resto)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico domina umbral alcanza extremos)
open CodexBAvocetasElMaximoEnLaAlturaDelResto (escala)
open CodexBAvocetasElResponsableTambienEsPregunta (Record entra origen_maximo)
open CodexBAvocetasUnMaximoSinEmpates (unidad no_iguales)
open CodexBAvocetasUnFinalCortoParaElMaximo (potencia)
open CodexBAvocetasDeUnaColumnaBinariaATres (preimagen)
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas nuevas exacta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores (levanta muchos)
open CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos (techo antes piso minimo)

theorem extiende (f : Firma d i w y) (a : 2^(d-w+r)≤3^r) :
    ∃m≤d+r, ∃u z, w≤u ∧ Record m u z ∧ z%3^w=y := by
  obtain ⟨j,b,g,t⟩ := muchos f r
  obtain ⟨u,l,c⟩ := alcanza (d+r) (w+r) b
  have k := minimo g a l c
  have e := (cota g l).2
  refine ⟨altura b u,by omega,u,b%3^u,k,origen_maximo g l c,?_⟩
  rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 k)]

theorem barato (f : Firma d i w y) :
    ∃m≤d+2*(d-w), ∃u z, w≤u ∧ Record m u z ∧ z%3^w=y := by
  apply extiende f
  rw [add_comm]
  exact potencia le_rfl

theorem sin_tope (f : Firma d i w y) (n : ℕ) :
    ∃m≤d+n+2*(d-w), ∃u z, w+n≤u ∧ Record m u z ∧ z%3^w=y := by
  obtain ⟨j,b,g,t⟩ := muchos f n
  obtain ⟨m,l,u,z,a,c,e⟩ := barato g
  rw [Nat.add_sub_add_right] at l
  refine ⟨m,l,u,z,a,c,?_⟩
  have r : w≤w+n := Nat.le_add_right _ _
  rwa [←Nat.mod_mod_of_dvd z (pow_dvd_pow 3 r),e]

end CodexBAvocetasTodoRestoAlcanzaUnRecord
#print axioms CodexBAvocetasTodoRestoAlcanzaUnRecord.extiende
#print axioms CodexBAvocetasTodoRestoAlcanzaUnRecord.barato
#print axioms CodexBAvocetasTodoRestoAlcanzaUnRecord.sin_tope
