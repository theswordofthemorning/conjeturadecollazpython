import CodexBAvocetasOrigenesExponencialmenteGrandesEnUnaSucesionDeLargos

/- Codex B · R1741 · Avocetas. Dos puntos de igual período y peso con las primeras paridades iguales cargan toda la diferencia de cierre en los sufijos restantes. -/
namespace CodexBAvocetasLaDiferenciaEnteraAlVolverDespuesDeUnPrefijoComun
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

theorem dos_cierres (u : iterar (m+l) x=x) (v : iterar (m+l) (x+2^m*t)=x+2^m*t)
    (p : peso (m+l) x=peso (m+l) (x+2^m*t)) :
    2^(m+l)*t+extra l (iterar m x)=
      3^peso (m+l) x*t+extra l (iterar m (x+2^m*t)) := by
  obtain ⟨a,c⟩ := alzar m x t
  rw [suma,suma,c] at p
  have s := Nat.add_left_cancel p
  rw [sumar] at u v
  have f := identidad l (iterar m x)
  have g := identidad l (iterar m (x+2^m*t))
  rw [u] at f
  rw [v,←s] at g
  have b : 3^peso l (iterar m x)*iterar m (x+2^m*t)=
      3^peso l (iterar m x)*(iterar m x+3^peso m x*t) := by rw [a]
  rw [b] at g
  rw [suma,pow_add,pow_add]
  nlinarith only [f,g]

theorem tras_resto (u : iterar (m+l) x=x) (v : iterar (m+l) y=y)
    (p : peso (m+l) x=peso (m+l) y) (e : x<y) (g : x≡y [MOD 2^m]) :
    ∃t>0,y=x+2^m*t ∧ peso l (iterar m x)=peso l (iterar m y) ∧
      2^(m+l)*t+extra l (iterar m x)=3^peso (m+l) x*t+extra l (iterar m y) := by
  obtain ⟨t,z⟩ := (Nat.modEq_iff_dvd' e.le).mp g
  have b : y=x+2^m*t := by omega
  subst y
  refine ⟨t,?_,rfl,?_,dos_cierres u v p⟩
  · by_contra! q
    rw [show t=0 by omega,mul_zero,add_zero] at e
    exact lt_irrefl _ e
  rw [suma,suma,(alzar m x t).2] at p
  exact Nat.add_left_cancel p

end CodexBAvocetasLaDiferenciaEnteraAlVolverDespuesDeUnPrefijoComun
#print axioms CodexBAvocetasLaDiferenciaEnteraAlVolverDespuesDeUnPrefijoComun.dos_cierres
#print axioms CodexBAvocetasLaDiferenciaEnteraAlVolverDespuesDeUnPrefijoComun.tras_resto
