import CodexBAvocetasUnaCotaExponencialParaLosRecords

/- Codex B · R1293 · Avocetas. Al añadir impares sólo importa el cociente del máximo por el peso ternario. -/
namespace CodexBAvocetasLevantarSoloLoQuePideElMaximo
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
open CodexBAvocetasTodoRestoAlcanzaUnRecord (extiende barato sin_tope)
open CodexBAvocetasLasListasQueSeCuentan (pendientes records miembro presente cotas conserva)
open CodexBAvocetasLasSalidasSeInyectanEnLosRecords (salidas aqui compara suficiente)
open CodexBAvocetasTresComparacionesParaUnaPregunta (solo_maximo necesario)
open CodexBAvocetasUnMaximoSinEmpates (unico)

theorem antiguo (f : Firma d i w y) (a : u≤w) (b : z%3^w=y) (r : ℕ) :
    nivel (d+r) z u=nivel d y u*2^r := by
  have g := (cota f a).2
  have t : altura y u=altura z u := by rw [←b,recorta_resto a]
  rw [nivel,nivel,←t,mul_assoc,←pow_add,show d+r-altura y u=d-altura y u+r by omega]

theorem supera (f : Firma d i w y) (_g : Firma (d+r) j (w+r) z)
    (t : z%3^w=y) (v : pico d w y * 2^r≤3^(w+r))
    (e : pico (d+r) (w+r) z=nivel (d+r) z u) : w≤u := by
  by_contra! l
  have c := Nat.mul_le_mul_right (2^r) (domina (d:=d) (y:=y) l.le)
  rw [←antiguo f l.le t r] at c
  have f1 : pico (d+r) (w+r) z = nivel (d+r) z (w+r) := by
    refine le_antisymm ?_ (domina le_rfl)
    rw [e]
    exact (c.trans v).trans (Nat.le_mul_of_pos_right _ (by positivity : 0<2^(d+r-altura z (w+r))))
  have := unico e f1
  omega

theorem ajusta (f : Firma d i w y) (v : pico d w y * 2^r≤3^(w+r)) :
    ∃m≤d+r, ∃u z, w≤u ∧ u≤w+r ∧ Record m u z ∧ z%3^w=y := by
  obtain ⟨j,b,g,t⟩ := muchos f r
  obtain ⟨u,l,c⟩ := alcanza (d+r) (w+r) b
  have k := supera f g t v c
  have e := (cota g l).2
  refine ⟨altura b u,by omega,u,b%3^u,k,l,origen_maximo g l c,?_⟩
  rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 k)]

theorem coste (f : Firma d i w y) (v : pico d w y≤2^L*3^w) :
    ∃m≤d+2*L, ∃u z, w≤u ∧ u≤w+2*L ∧ Record m u z ∧ z%3^w=y := by
  apply ajusta f
  refine (Nat.mul_le_mul_right _ v).trans ?_
  rw [mul_comm (2^L),mul_assoc,mul_comm (2^L),←pow_add,pow_add 3]
  exact Nat.mul_le_mul_left _ (potencia le_rfl)

end CodexBAvocetasLevantarSoloLoQuePideElMaximo
#print axioms CodexBAvocetasLevantarSoloLoQuePideElMaximo.antiguo
#print axioms CodexBAvocetasLevantarSoloLoQuePideElMaximo.supera
#print axioms CodexBAvocetasLevantarSoloLoQuePideElMaximo.ajusta
#print axioms CodexBAvocetasLevantarSoloLoQuePideElMaximo.coste
