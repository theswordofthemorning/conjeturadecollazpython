import CodexBAvocetasUnaListaDeUnionesVerificaUnaSumaLarga

/- Codex B · R2017 · Avocetas. Dos desigualdades enteras certifican que la suma todavía está por debajo del umbral y al añadir un paso ya lo alcanza. La monotonía decide a qué lado queda cualquier plazo. -/
namespace CodexBAvocetasUnaComparacionConElUltimoTerminoYLaSiguienteFecha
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
open CodexBAvocetasUnaListaDeUnionesVerificaUnaSumaLarga (elige leer bien_elegida correcto)

def borde_de_suma (H j : ℕ) (cs : List (ℕ × ℕ)) :=
  match leer cs [inicio] with
  | none => false
  | some v => decide (v.largo=H ∧ 3*v.t<(8*j+3)*unidad ∧
      (8*j+3)*unidad≤3*(v.s+v.a))

theorem confirma {cs : List (ℕ × ℕ)} (h : borde_de_suma H j cs=true) :
    Test H j ∧ ¬Test (H+1) j := by
  unfold borde_de_suma at h
  cases u : leer cs [inicio] with
  | none => rw [u] at h;contradiction
  | some v =>
    rw [u] at h
    have f := correcto (fun _ b=>by simp only [List.mem_singleton] at b;rw [b];exact primera) u
    obtain ⟨rfl,p,q⟩ := of_decide_eq_true h
    have a : 3*lee v.t<8*(j:ℚ)+3 := by
      rw [lee,←mul_div_assoc,div_lt_iff₀ pos]
      exact_mod_cast p
    have b : 8*(j:ℚ)+3≤3*(lee v.s+lee v.a) := by
      rw [←adicion,lee,←mul_div_assoc,le_div_iff₀ pos]
      exact_mod_cast q
    have r : total (v.largo+1)=total v.largo+fase v.largo := sum_range_succ ..
    unfold Test
    constructor
    · linarith only [a,f.2.2.2.2]
    linarith only [b,f.2.2.2.1,f.1,r]

theorem frontera {cs : List (ℕ × ℕ)} (h : borde_de_suma H j cs=true) (K : ℕ) :
    Test K j ↔ K≤H := by
  have t := confirma h
  unfold Test at *
  constructor
  · intro a
    by_contra! p
    linarith only [crece (show H+1≤K by omega),a,t.2]
  intro p
  linarith only [crece p,t.1]

end CodexBAvocetasUnaComparacionConElUltimoTerminoYLaSiguienteFecha
#print axioms CodexBAvocetasUnaComparacionConElUltimoTerminoYLaSiguienteFecha.confirma
#print axioms CodexBAvocetasUnaComparacionConElUltimoTerminoYLaSiguienteFecha.frontera
