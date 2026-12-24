import CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues

/- Codex B · R2010 · Avocetas. Todos los máximos parciales de la franja se realizan a la vez. La mayor suma sin descontar al rival es exactamente tres medios de la suma de las fases uno a L. -/
namespace CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja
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

theorem posible (L : ℕ) : Posible (fun i=>inferior (i+1)) L := by
  refine ⟨by decide +kernel,fun i _=>?_⟩
  have t := CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.siguiente (i+1)
  dsimp only [inferior]
  omega

theorem maxima (h : ∀i≤L,peso i z=inferior (i+1)) :
    (∃α,Franja α L z) ∧ ∀i≤L,inversa i z=3/2*fase (i+1) := by
  have g (i : ℕ) (b : i≤L) : inversa i z=3/2*fase (i+1) := by rw [inversa,h _ b,valor]
  have t : (range (L+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨k,a,b⟩ := exists_max_image _ (fun i=>inversa i z) t
  have r := g k (Nat.le_of_lt_succ (mem_range.mp a))
  have u : inversa k z<3/2 := by linarith only [r,tope_estricto k]
  refine ⟨⟨inversa k z,?_,u,fun i l=>⟨b i (mem_range.mpr (by omega)),?_⟩⟩,g⟩
  · simpa [inversa,peso] using b 0 (mem_range.mpr (by omega))
  linarith only [u,g i l,(rango (i+1)).1]

theorem caso (L : ℕ) : ∃z<2^L,∃α,Franja α L z ∧ ∀i≤L,inversa i z=3/2*fase (i+1) := by
  obtain ⟨z,p,g⟩ := realiza (posible L)
  obtain ⟨⟨α,w⟩,b⟩ := maxima g
  exact ⟨z,p,α,w,b⟩

theorem valor_suma (L : ℕ) : ∑i ∈ range L,3/2*fase (i+1)=3/2*(total (L+1)-1) := by
  rw [←mul_sum,total,sum_range_succ',show fase 0=1 by
    norm_num [fase,factor,show minimo 0=0 by decide +kernel]]
  ring

theorem suma_maxima (L : ℕ) :
    IsGreatest {v : ℚ | ∃z α,Franja α L z ∧ v=∑i ∈ range L,inversa i z}
      (3/2*(total (L+1)-1)) := by
  obtain ⟨z,_,α,w,b⟩ := caso L
  rw [←valor_suma]
  refine ⟨⟨z,α,w,sum_congr rfl fun i v=>(b i (mem_range.mp v).le).symm⟩,?_⟩
  rintro r ⟨x,β,p,rfl⟩
  exact sum_le_sum fun _ l=>tope p (mem_range.mp l).le

end CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja
#print axioms CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja.posible
#print axioms CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja.maxima
#print axioms CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja.caso
#print axioms CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja.valor_suma
#print axioms CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja.suma_maxima
