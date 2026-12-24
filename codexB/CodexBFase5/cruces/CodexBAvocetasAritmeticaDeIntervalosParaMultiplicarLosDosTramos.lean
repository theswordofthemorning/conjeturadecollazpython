import CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas

/- Codex B · R2013 · Avocetas. Una unidad fija de treinta decimales permite comparar los productos con un tercio y acotar cada multiplicación por dos enteros vecinos. Todas las afirmaciones se expresan en racionales. -/
namespace CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos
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

def unidad : ℕ := 10^30
def lee (n : ℕ) : ℚ := n/(unidad:ℚ)
def mul_i (n m : ℕ) := n*m/unidad
def mul_s (n m : ℕ) := mul_i n m+1

theorem pos : 0<(unidad:ℚ) := by norm_num [unidad]

theorem nneg (n : ℕ) : 0≤lee n := div_nonneg (by positivity) pos.le

theorem uno : lee unidad=1 := div_self pos.ne'

theorem adicion (a b : ℕ) : lee (a+b)=lee a+lee b := by rw [lee,lee,lee,Nat.cast_add,add_div]

theorem multiplo (a b : ℕ) : lee (a*b)=a*lee b := by
  rw [lee,lee,Nat.cast_mul,mul_div_assoc]

theorem suelo (a b : ℕ) : lee (mul_i a b)≤lee a*lee b := by
  have p : mul_i a b*unidad≤a*b := Nat.div_mul_le_self _ _
  rw [lee,lee,lee,div_mul_div_comm,div_le_div_iff₀ pos (mul_pos pos pos),←mul_assoc]
  exact_mod_cast Nat.mul_le_mul_right unidad p

theorem techo (a b : ℕ) : lee a*lee b≤lee (mul_s a b) := by
  have p : a*b≤mul_s a b*unidad := by
    unfold mul_s mul_i
    rw [Nat.succ_mul]
    have r := Nat.mod_lt (a*b) (by decide : 0<unidad)
    have e := Nat.mod_add_div (a*b) unidad
    rw [mul_comm unidad] at e
    omega
  rw [lee,lee,lee,div_mul_div_comm,div_le_div_iff₀ (mul_pos pos pos) pos,←mul_assoc]
  exact_mod_cast Nat.mul_le_mul_right unidad p

theorem menor (h : unidad*unidad<3*a*b) : 1/3<lee a*lee b := by
  rw [lee,lee,div_mul_div_comm,div_lt_div_iff₀ (by norm_num) (mul_pos pos pos),
    one_mul,mul_comm _ (3:ℚ),←mul_assoc]
  exact_mod_cast h

theorem mayor (h : 3*a*b≤unidad*unidad) : lee a*lee b≤1/3 := by
  rw [lee,lee,div_mul_div_comm,div_le_div_iff₀ (mul_pos pos pos) (by norm_num),
    one_mul,mul_comm _ (3:ℚ),←mul_assoc]
  exact_mod_cast h

end CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos
#print axioms CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos.pos
#print axioms CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos.nneg
#print axioms CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos.uno
#print axioms CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos.adicion
#print axioms CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos.multiplo
#print axioms CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos.suelo
#print axioms CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos.techo
#print axioms CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos.menor
#print axioms CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos.mayor
