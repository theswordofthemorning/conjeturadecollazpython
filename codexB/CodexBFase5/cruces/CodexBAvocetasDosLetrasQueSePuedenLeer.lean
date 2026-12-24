import CodexBAvocetasLasSalidasSeInyectanEnLosRecords

/- Codex B · R1290 · Avocetas. La salida de un impar o de un impar seguido de un par determina la letra aplicada por el residuo módulo tres y permite recobrar la salida de partida. -/
namespace CodexBAvocetasDosLetrasQueSePuedenLeer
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
open CodexBAvocetasLosDosExtremosDeUnaFirma (non par)
open CodexBAvocetasCincoNivelesDeMargen (eleva)

noncomputable def paso (w b y : ℕ) (l : b≤1) := Classical.choose (elige w y l)

noncomputable def uno (w y : ℕ) := paso w 1 y le_rfl

noncomputable def dos (w y : ℕ) := paso (w+1) 0 (uno w y) (by decide)

theorem letra (w y : ℕ) : Paso w y 1 (uno w y) := Classical.choose_spec (elige w y le_rfl)

theorem ambas (w y : ℕ) : Paso (w+1) (uno w y) 0 (dos w y) :=
  Classical.choose_spec (elige (w+1) (uno w y) (by decide : 0≤1))

theorem restos (w y : ℕ) : uno w y%3=2 ∧ dos w y%3=1 := by
  have a := (non ..).mp (letra w y)
  have b := (par ..).mp (ambas w y)
  rw [pow_succ] at b
  omega

theorem primero (a : y<3^w) (b : z<3^w) (e : uno w y=uno w z) : y=z := by
  have f := (non ..).mp (letra w y)
  have g := (non ..).mp (letra w z)
  omega

theorem segundo (a : y<3^w) (b : z<3^w) (e : dos w y=dos w z) : y=z := by
  apply primero a b
  have f := (non ..).mp (letra w y)
  have g := (non ..).mp (letra w z)
  have u := (par ..).mp (ambas w y)
  have v := (par ..).mp (ambas w z)
  rw [pow_succ] at u v
  omega

end CodexBAvocetasDosLetrasQueSePuedenLeer
#print axioms CodexBAvocetasDosLetrasQueSePuedenLeer.letra
#print axioms CodexBAvocetasDosLetrasQueSePuedenLeer.ambas
#print axioms CodexBAvocetasDosLetrasQueSePuedenLeer.restos
#print axioms CodexBAvocetasDosLetrasQueSePuedenLeer.primero
#print axioms CodexBAvocetasDosLetrasQueSePuedenLeer.segundo
