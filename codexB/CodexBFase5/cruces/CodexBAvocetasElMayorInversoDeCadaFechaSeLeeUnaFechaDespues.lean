import CodexBAvocetasCientoSieteMilPasosYMasDeCincuentaYDosMillones

/- Codex B · R2009 · Avocetas. La menor cuenta de impares de la franja a fecha i es el entero inferior de la fecha siguiente. Así se acota la inversa por tres medios de la fase siguiente. -/
namespace CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues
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

theorem valor (i : ℕ) : 2^i/3^inferior (i+1)=(3:ℚ)/2*fase (i+1) := by
  rw [fase,factor,resta (show 0< i+1 by omega),pow_succ,pow_succ]
  field_simp

theorem peso_minimo (w : Franja α L z) (l : i≤L) : inferior (i+1)≤peso i z := by
  have a := (w.2.2 i l).1.trans_lt w.2.1
  rw [inversa,div_lt_div_iff₀ (by positivity) (by norm_num),mul_comm (3:ℚ)] at a
  have t : 2^(i+1)≤3^(peso i z+1) := by
    rw [pow_succ,pow_succ]
    exact_mod_cast a.le
  have b : minimo (i+1)≤peso i z+1 := Nat.clog_le_of_le_pow t
  rw [resta (by omega)] at b
  omega

theorem tope (w : Franja α L z) (l : i≤L) : inversa i z≤3/2*fase (i+1) := by
  rw [←valor,inversa]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (peso_minimo w l))

theorem tope_estricto (i : ℕ) : fase (i+1)<1 := by
  rw [fase,factor,div_lt_one (by positivity)]
  exact_mod_cast (piso _).lt_of_ne (distinta i _)

end CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues
#print axioms CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues.valor
#print axioms CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues.peso_minimo
#print axioms CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues.tope
#print axioms CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues.tope_estricto
