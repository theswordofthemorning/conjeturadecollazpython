import CodexBAvocetasLaDiferenciaEnteraAlVolverDespuesDeUnPrefijoComun

/- Codex B · R1742 · Avocetas. El margen entre las dos potencias no supera la diferencia entre los sumandos de los sufijos. Si esos finales son cortos se distinguen todos los restos. -/
namespace CodexBAvocetasCuantoDebeVariarElFinalDeDosPuntosPeriodicos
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

def margen (k w : ℕ) := 2^k-3^w

theorem exige (u : iterar (m+l) x=x) (v : iterar (m+l) y=y)
    (p : peso (m+l) x=peso (m+l) y) (e : x<y) (g : x≡y [MOD 2^m])
    (f : 0<x) (a : 0<m+l) :
    peso l (iterar m x)=peso l (iterar m y) ∧
    margen (m+l) (peso (m+l) x)+extra l (iterar m x)≤extra l (iterar m y) := by
  obtain ⟨t,l₁,_,c,r⟩ := tras_resto u v p e g
  have h := vuelta f u a
  have z : margen (m+l) (peso (m+l) x)+3^peso (m+l) x=2^(m+l) := Nat.sub_add_cancel h.le
  rw [←z,add_mul] at r
  have y₁ := Nat.le_mul_of_pos_right (margen (m+l) (peso (m+l) x)) l₁
  exact ⟨c,by omega⟩

theorem separa (u : iterar (m+l) x=x) (v : iterar (m+l) y=y)
    (p : peso (m+l) x=peso (m+l) y) (g : x≡y [MOD 2^m])
    (f : 0<x) (b : 0<y) (a : 0<m+l)
    (t : 3^l<2^l+margen (m+l) (peso (m+l) x)) : x=y := by
  rcases lt_trichotomy x y with e|e|e
  · have h := (exige u v p e g f a).2
    have z := diferencia l (iterar m y)
    omega
  · exact e
  have h := (exige v u p.symm e g.symm b a).2
  rw [←p] at h
  have z := diferencia l (iterar m x)
  omega

end CodexBAvocetasCuantoDebeVariarElFinalDeDosPuntosPeriodicos
#print axioms CodexBAvocetasCuantoDebeVariarElFinalDeDosPuntosPeriodicos.exige
#print axioms CodexBAvocetasCuantoDebeVariarElFinalDeDosPuntosPeriodicos.separa
