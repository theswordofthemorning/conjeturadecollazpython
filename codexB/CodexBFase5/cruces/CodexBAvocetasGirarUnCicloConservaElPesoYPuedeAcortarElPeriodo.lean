import CodexBAvocetasDosUltimasParidadesNoBastanParaQueDifieranDosPuntosDelCiclo

/- Codex B · R1744 · Avocetas. Los puntos de una vuelta conservan el peso de cierre. Dos posiciones con los mismos primeros bits hasta dos antes del final producen una vuelta más corta. -/
namespace CodexBAvocetasGirarUnCicloConservaElPesoYPuedeAcortarElPeriodo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnaRepeticionDescartaLaRama (vuelta)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo limite Ras)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (altura)
open CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo (Ventana)
open CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana (lugar chico iguales)
open CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo (colision)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (gasto total)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (desigual)
open CodexBAvocetasCadaBloqueConUnExcesoInteriorPagaDosFichas (dos)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaDiferenciaEnteraAlVolverDespuesDeUnPrefijoComun (dos_cierres tras_resto)
open CodexBAvocetasCuantoDebeVariarElFinalDeDosPuntosPeriodicos (margen exige separa)
open CodexBAvocetasDosUltimasParidadesNoBastanParaQueDifieranDosPuntosDelCiclo (ocho cinco extras dos_pasadas)
open CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso (alarga periodo)

theorem gira (e : iterar p n=iterar (p+k) n) (i : ℕ) :
    iterar k (iterar (p+i) n)=iterar (p+i) n := periodo e (by omega)

theorem pesos (e : iterar p n=iterar (p+k) n) (i : ℕ) :
    peso k (iterar (p+i) n)=peso k (iterar p n) := by
  have f := suma k i (iterar p n)
  have v : iterar k (iterar p n)=iterar p n := by rw [←sumar,←e]
  rw [v,add_comm k i,suma] at f
  rw [sumar]
  omega

theorem recorta (e : iterar p n=iterar (p+k) n) (g : i<j) (q : j<k)
    (t : iterar (p+i) n=iterar (p+j) n) :
    ∃l,0<l ∧ l<k ∧ iterar p n=iterar (p+l) n := by
  have w := alarga t (k-j)
  rw [show p+j+(k-j)=p+k by omega,←e,add_assoc] at w
  exact ⟨_,by omega,by omega,w.symm⟩

theorem corta (l : 0<m) (u : 0<n) (e : iterar p n=iterar (p+(m+2)) n)
    (w : Ventana (2*m+1) n p) :
    ∃j,0<j ∧ j<m+2 ∧ iterar p n=iterar (p+j) n := by
  obtain ⟨i,_,j,q,g,t⟩ := colision w
  exact recorta e g (by omega) (dos_pasadas (gira e i) (gira e j)
    ((pesos e i).trans (pesos e j).symm) t (BasesPadres.positivo _ n u)
    (BasesPadres.positivo _ n u) l)

end CodexBAvocetasGirarUnCicloConservaElPesoYPuedeAcortarElPeriodo
#print axioms CodexBAvocetasGirarUnCicloConservaElPesoYPuedeAcortarElPeriodo.gira
#print axioms CodexBAvocetasGirarUnCicloConservaElPesoYPuedeAcortarElPeriodo.pesos
#print axioms CodexBAvocetasGirarUnCicloConservaElPesoYPuedeAcortarElPeriodo.recorta
#print axioms CodexBAvocetasGirarUnCicloConservaElPesoYPuedeAcortarElPeriodo.corta
