import CodexBAvocetasCuantoDebeVariarElFinalDeDosPuntosPeriodicos

/- Codex B · R1743 · Avocetas. Para un período de al menos tres, las primeras paridades hasta dos antes del cierre distinguen los puntos de igual peso. -/
namespace CodexBAvocetasDosUltimasParidadesNoBastanParaQueDifieranDosPuntosDelCiclo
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

theorem ocho (w : ℕ) : 3^w%8=1 ∨ 3^w%8=3 := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with f|f <;> rw [f] <;> decide

theorem cinco (h : 3≤k) (v : 3^w<2^k) : 5≤margen k w := by
  have p : 2^k%8=0 := Nat.mod_eq_zero_of_dvd (show 2^3∣2^k from pow_dvd_pow 2 h)
  have t := ocho w
  unfold margen
  omega

theorem extras (t : peso 2 x=peso 2 y) : extra 2 y≤extra 2 x+1 := by
  rw [partes,partes,partes,partes] at t
  simp only [extra]
  have a := Nat.mod_lt (iterar 0 x) (by decide : 0<2)
  have b := Nat.mod_lt (iterar 1 x) (by decide : 0<2)
  have c := Nat.mod_lt (iterar 0 y) (by decide : 0<2)
  have d := Nat.mod_lt (iterar 1 y) (by decide : 0<2)
  have e : peso 0 x=0 := by simp [peso]
  have f : peso 0 y=0 := by simp [peso]
  split_ifs <;> omega

theorem dos_pasadas (u : iterar (m+2) x=x) (v : iterar (m+2) y=y)
    (p : peso (m+2) x=peso (m+2) y) (g : x≡y [MOD 2^m])
    (f : 0<x) (b : 0<y) (a : 0<m) : x=y := by
  have z := cinco (by omega : 3≤m+2) (vuelta f u (by omega))
  rcases lt_trichotomy x y with e|e|e
  · obtain ⟨c,w⟩ := exige u v p e g f (by omega)
    have h := extras c
    omega
  · exact e
  obtain ⟨c,w⟩ := exige v u p.symm e g.symm b (by omega)
  rw [←p] at w
  have h := extras c
  omega

end CodexBAvocetasDosUltimasParidadesNoBastanParaQueDifieranDosPuntosDelCiclo
#print axioms CodexBAvocetasDosUltimasParidadesNoBastanParaQueDifieranDosPuntosDelCiclo.ocho
#print axioms CodexBAvocetasDosUltimasParidadesNoBastanParaQueDifieranDosPuntosDelCiclo.cinco
#print axioms CodexBAvocetasDosUltimasParidadesNoBastanParaQueDifieranDosPuntosDelCiclo.extras
#print axioms CodexBAvocetasDosUltimasParidadesNoBastanParaQueDifieranDosPuntosDelCiclo.dos_pasadas
