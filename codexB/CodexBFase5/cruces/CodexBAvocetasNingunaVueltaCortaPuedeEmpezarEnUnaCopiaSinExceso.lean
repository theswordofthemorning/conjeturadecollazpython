import CodexBAvocetasDosPlazosParaVolverACopiarTodaLaPalabra

/- Codex B · R1735 · Avocetas. Al copiar el principio de la guía desde una fecha sin exceso, cada prefijo local queda firme. La visita no puede regresar en ese tramo. -/
namespace CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnaRepeticionDescartaLaRama (vuelta)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente Ras)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (altura)
open CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo (Ventana)
open CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo (colision)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (gasto total avanza)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (desigual)
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (Copia)
open CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior (Salto hay_salto)
open CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto (encuentra)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}

theorem alarga (e : iterar i y=iterar j y) (k : ℕ) :
    iterar (i+k) y=iterar (j+k) y := by rw [sumar,sumar,e]

theorem periodo (e : iterar i y=iterar (i+k) y) (l : i≤j) :
    iterar k (iterar j y)=iterar j y := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [←sumar,show i+t+k=i+k+t by omega,←alarga e t]

theorem local_firme (v : Previa h y) (p : peso i y=minimo i)
    (w : Copia L i) (t : k≤L) (l : i+k<h) :
    2^k≤3^peso k (iterar i y) := by
  have f := limite v l
  rw [suma,p,w k t] at f
  exact (piso k).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem sin_vuelta (v : Previa h y) (u : 0<y) (p : peso i y=minimo i)
    (w : Copia L i) (g : 0<k) (t : k≤L) (l : i+k<h) :
    iterar k (iterar i y)≠iterar i y := by
  intro e
  exact (vuelta (u.trans_le (inferior v (by omega))) e g).not_ge (local_firme v p w t l)

end CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso
#print axioms CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso.alarga
#print axioms CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso.periodo
#print axioms CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso.local_firme
#print axioms CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso.sin_vuelta
