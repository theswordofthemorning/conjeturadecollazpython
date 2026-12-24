import CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque

/- Codex B · R2012 · Avocetas. Si la mínima fase del segundo tramo multiplicada por la fase de enlace supera un tercio, se pueden sumar los dos tramos sin normalizaciones interiores. Sólo el punto final puede requerir un factor tres. -/
namespace CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas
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

theorem fase_positiva (i : ℕ) : 0<fase i := (by norm_num : (0:ℚ)<1/3).trans (rango i).1

theorem directa (u : 1/3<fase i*fase j) : fase (i+j)=fase i*fase j :=
  llega u ((mul_le_of_le_one_right (fase_positiva i).le (rango j).2).trans (rango i).2)

theorem reescala (u : fase i*fase j≤1/3) : fase (i+j)=3*(fase i*fase j) := by
  have z : 1/3<3*(fase i*fase j) := by
    have q := mul_lt_mul_of_pos_right (rango i).1 (fase_positiva j)
    have r := (rango j).1
    linarith
  have g : 0<minimo i+minimo j := by
    by_contra! e
    rw [fase,fase,factor,factor,show minimo i=0 by omega,show minimo j=0 by omega,
      pow_zero,div_one,div_one,←pow_add] at u
    have a : (1:ℚ)≤2^(i+j) := one_le_pow₀ (by norm_num)
    linarith
  obtain ⟨w,h⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
  have a : 3*(fase i*fase j)=factor (i+j) w := by
    rw [fase,fase,←CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma,h,factor,factor,pow_succ]
    field_simp
  have b : factor (i+j) w≤1 := by linarith
  rw [a] at z ⊢
  rw [fase,unica z b]

theorem recorta (p : ∀k<j,1/3<fase i*fase k) :
    total (i+j)=total i+fase i*total j := by
  unfold total
  rw [sum_range_add,mul_sum]
  exact congrArg _ (sum_congr rfl fun k a=>directa (p k (mem_range.mp a)))

end CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas
#print axioms CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas.fase_positiva
#print axioms CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas.directa
#print axioms CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas.reescala
#print axioms CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas.recorta
