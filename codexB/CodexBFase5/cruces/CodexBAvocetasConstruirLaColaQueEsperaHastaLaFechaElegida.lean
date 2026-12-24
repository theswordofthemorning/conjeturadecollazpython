import CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto

/- Codex B · R1686 · Avocetas. Un tramo de unos seguido de ceros realiza cualquier fecha permitida por los dos mínimos. La última letra tiene que ser cero. -/
namespace CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasEmpezarDespuesDelMinimo (Firme)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (Primer Corte mirar correcto verifica primero)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa estricto)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (Rama Orden Faltan Empareja minimo_le bajo monotono limite_peso firmeza ultima)
open CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto (despeja domina previa_sola condicion)

def perfil (k v i j : ℕ) := min j (minimo (k+i)-v)

theorem posible (k v i : ℕ) : Posible (perfil k v i) (i+1) := by
  constructor
  · simp [perfil]
  intro j _
  unfold perfil
  omega

theorem hay_cola (k v i : ℕ) :
    ∃z<2^(i+1),∀j≤ i+1,peso j z=perfil k v i j :=
  realiza (posible k v i)

theorem lento (j k : ℕ) : minimo (k+j)≤minimo k+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←add_assoc]
    have := (siguiente (k+j)).2
    omega

theorem tipo (b : Rama k v y z) (t : Faltan d u k v i) (o : Orden d u k v)
    (e : ∀j≤ i+1,peso j z=perfil k v i j) : Primer (k+i+1) y := by
  have s := firmeza b
  apply (ultima b i).mpr
  constructor
  · intro j l
    have a := lento j k
    have g := monotono (show k+j≤k+i by omega)
    rw [e j (by omega),perfil]
    omega
  rw [e _ le_rfl,perfil]
  have g := domina o (i+1)
  rw [←add_assoc,←add_assoc] at g
  unfold Faltan at t
  omega

end CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida
#print axioms CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida.posible
#print axioms CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida.hay_cola
#print axioms CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida.lento
#print axioms CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida.tipo
