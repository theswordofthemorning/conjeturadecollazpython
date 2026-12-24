import CodexBAvocetasLaSumaUnidaConservaTodosLosIntervalos

/- Codex B · R2016 · Avocetas. El programa de verificación empieza con el tramo unitario y sólo admite concatenaciones demostradas. Cada instrucción da dos índices en la lista de tramos ya calculados. -/
namespace CodexBAvocetasUnaListaDeUnionesVerificaUnaSumaLarga
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja escala limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo resta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R S : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (llega unica)
open CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia (total)
open CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales (positiva_total)
open CodexBAvocetasCadaDescarteActualizaCuatroResultadosDelLaboratorio (Proteccion lleva)
open CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues (valor peso_minimo tope tope_estricto)
open CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja (posible maxima caso valor_suma suma_maxima)
open CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque (crece cuenta Test falla)
open CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas (fase_positiva directa reescala recorta)
open CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos (unidad lee mul_i mul_s pos nneg uno adicion multiplo suelo techo menor mayor)
open CodexBAvocetasLosDatosQueSeConservanAlUnirDosSumasDeFases (Ficha Bien Cabe factor_final une fase_unida interior)
open CodexBAvocetasLaSumaUnidaConservaTodosLosIntervalos (creciente inicio primera correcta)

def elige (xs : List Ficha) (i : ℕ) := xs[i]?.getD inicio

def leer : List (ℕ × ℕ) → List Ficha → Option Ficha
  | [],xs => some (elige xs 0)
  | (i,j)::cs,xs =>
    let x := elige xs i
    let y := elige xs j
    if unidad*unidad<3*x.a*y.c ∧
       (unidad*unidad<3*x.a*y.a ∨ 3*x.b*y.b≤unidad*unidad) then
      leer cs (une x y::xs)
    else none

theorem bien_elegida {xs : List Ficha} (h : ∀x ∈ xs,Bien x) (i : ℕ) :
    Bien (elige xs i) := by
  unfold elige
  cases a : xs[i]? with
  | none => exact primera
  | some x => exact h _ (List.mem_of_getElem? a)

theorem correcto {cs : List (ℕ × ℕ)} {xs : List Ficha} {v : Ficha}
    (f : ∀x ∈ xs,Bien x) (h : leer cs xs=some v) : Bien v := by
  induction cs generalizing xs with
  | nil =>
    simp only [leer,Option.some.injEq] at h
    rw [←h]
    exact bien_elegida f _
  | cons par cs ih =>
    obtain ⟨i,j⟩ := par
    rw [leer] at h
    split at h
    next r =>
      refine ih (fun x a=>?_) h
      rcases List.mem_cons.mp a with rfl|t
      · exact correcta (bien_elegida f i) (bien_elegida f j) r
      exact f _ t
    contradiction

end CodexBAvocetasUnaListaDeUnionesVerificaUnaSumaLarga
#print axioms CodexBAvocetasUnaListaDeUnionesVerificaUnaSumaLarga.bien_elegida
#print axioms CodexBAvocetasUnaListaDeUnionesVerificaUnaSumaLarga.correcto
