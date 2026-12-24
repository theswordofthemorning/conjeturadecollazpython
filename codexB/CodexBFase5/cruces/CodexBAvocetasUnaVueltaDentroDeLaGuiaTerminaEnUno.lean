import CodexBAvocetasGirarUnCicloConservaElPesoYPuedeAcortarElPeriodo

/- Codex B · R1745 · Avocetas. Una repetición de paso k con los pesos de la guía hasta dos veces k menos tres se reduce a una vuelta de uno o dos pasos. -/
namespace CodexBAvocetasUnaVueltaDentroDeLaGuiaTerminaEnUno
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
open CodexBAvocetasGirarUnCicloConservaElPesoYPuedeAcortarElPeriodo (gira pesos recorta corta)

theorem pequena (e : iterar k x=x) (p : 0<k) (q : k≤2) :
    x≤1 ∨ iterar 1 x≤1 := by
  have t : iterar 2 x=x := by
    rcases (by omega : k=1 ∨ k=2) with h|h
    · subst k
      rw [show 2=1+1 by decide,sumar,e,e]
    rwa [←h]
  simp only [iterar] at t ⊢
  unfold T at t ⊢
  split_ifs at * <;> omega

theorem prohibida (u : 0<n) (a : 1< iterar p n) (b : 1< iterar (p+1) n)
    (g : 0<k) (e : iterar p n=iterar (p+k) n) (w : Ventana (2*k-3) n p) : False := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases l : k≤2
    · rw [sumar] at e b
      exact (pequena e.symm g l).elim a.not_ge b.not_ge
    obtain ⟨m,z⟩ : ∃m,k=m+2 := ⟨k-2,by omega⟩
    subst k
    obtain ⟨j,q,r,v⟩ := corta (by omega) u e (show Ventana (2*m+1) n p from
      fun i c=>w i (by omega))
    exact ih j r q v fun i c=>w i (by omega)

theorem imposible (u : 1<n) (v : Previa h n)
    (g : 0<k) (l : p+k<h) (e : iterar p n=iterar (p+k) n)
    (w : Ventana (2*k-3) n p) : False :=
  prohibida (by omega) (u.trans_le (inferior v (by omega)))
    (u.trans_le (inferior v (by omega))) g e w

end CodexBAvocetasUnaVueltaDentroDeLaGuiaTerminaEnUno
#print axioms CodexBAvocetasUnaVueltaDentroDeLaGuiaTerminaEnUno.pequena
#print axioms CodexBAvocetasUnaVueltaDentroDeLaGuiaTerminaEnUno.prohibida
#print axioms CodexBAvocetasUnaVueltaDentroDeLaGuiaTerminaEnUno.imposible
