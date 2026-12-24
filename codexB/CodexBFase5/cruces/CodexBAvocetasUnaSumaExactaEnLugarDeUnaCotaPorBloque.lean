import CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja

/- Codex B · R2011 · Avocetas. El examen del plazo rival H utiliza sólo la suma de las H primeras fases. El tamaño del último bloque deja de influir en el resultado. -/
namespace CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque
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

theorem crece (q : L≤H) : total L≤total H :=
  sum_le_sum_of_subset_of_nonneg (range_mono q)
    fun i _ _=>le_trans (by norm_num : (0:ℚ)≤1/3) (rango i).1.le

theorem cuenta (w : Franja α L z) (h : Paralela L z (z+j)) :
    8*(j:ℚ)+2*(∑i ∈ range L,inversa i (z+j))≤3*(total (L+1)-1) := by
  have e := diferencia h
  rw [sum_sub_distrib] at e
  push_cast at e
  have r := (suma_maxima L).2
    (show (∑i ∈ range L,inversa i z) ∈ {v : ℚ | ∃z α,Franja α L z ∧ v=∑i ∈ range L,inversa i z}
      from ⟨z,α,w,rfl⟩)
  linarith only [e,r]

def Test (H j : ℕ) := 3*(total H-1)<8*j

theorem falla (a : Descartadas J) (u : J%6=4) (p : Test H (J+6)) : ¬Escapa H := by
  rintro ⟨L,j,l,_,b,α,n,w,h⟩
  have g : (J:ℚ)+6≤j := by
    have t : J<j := lt_of_not_ge fun v=>a j v b ⟨L,b,α,n,w,h⟩
    exact_mod_cast (by omega : J+6≤j)
  have f : 0≤∑i ∈ range L,inversa i (n+j) := sum_nonneg fun _ _=>(positiva ..).le
  unfold Test at p
  push_cast at p
  linarith only [cuenta w h,crece l,p,g,f]

end CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque
#print axioms CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque.crece
#print axioms CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque.cuenta
#print axioms CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque.falla
