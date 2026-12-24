import CodexBUnaSolaCifraDeBaseOcho

/- Codex B · R407. Cota bilateral mediante un residuo. Un escape o un ciclo no trivial mantienen la cifra por encima de una barrera explícita. -/
namespace CodexBComparacionQueRecuperaLaEntrada
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBCopiasEnProgresion (positivo)
open CodexBDosBloquesDeParidad (Iguales criterio)
open IgualdadIdentitaria (Identicos LlegaA1 Collatz llega_a_1_iff)
open CodexBUnDigitoEnTresFechas (tinta Lee Admite Siempre separa cero uno parte prolonga abre corta prueba unico)
open CodexBLaUnicaFraccionDeUnMapa (escala divide inicio escala_total mismo cruza resto pega)
open CodexBElIntervaloDeDoceEnteros (den Cabe rango absorbe dentro atrapa)
open CodexBCuatroEstadosTrasLaContraccion (avanza decodifica)
open CodexBPrecioInverso (primer)
open CodexBLecturaQueFuerzaElCiclo (Final Sobra reconoce alto forzado chico cabe sobra)
open CodexBLaEntradaPorElCuatro (Entrada unica cambia ciclo bucle llega existe ultimo tinta_ultima)
open CodexBNumeradorDeLaPrimeraEntrada (extremo num final lee completa forma sin_tres reducida altura_positiva altura)
open CodexBElDenominadorEsElReloj (perpetua resuelve denominador precio dilata exacto fecha finita criterio8)
open CodexBUnaSolaCifraDeBaseOcho (cifra acota lee_cifra exacta escala_cifra cierra)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

theorem comun (h : 0≤p) (l : p≤8*8^b) : Cabe p b (b+3) := by
  refine ⟨by omega,lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) (by positivity),?_⟩
  have t : p-11*3^b≤8*8^b := by
    have : 0<(3:ℤ)^b := by positivity
    omega
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left t (by positivity))
  rw [pow_add,pow_add _ b 3]
  have g : 0<(3:ℤ)^b*8^b := by positivity
  nlinarith only [g]

theorem tamano (e : Entrada x d) (u : d≤b) :
    0<3^(b-d)*num x d ∧ 3^(b-d)*num x d≤8*8^b := by
  obtain ⟨l,h⟩ := altura e
  have t : 0<num x d := lt_of_lt_of_le (by positivity) l
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 8^(b-d)*(8*8^d) := mul_le_mul
      (pow_le_pow_left₀ (by decide : (0:ℤ)≤3) (by decide) _) h t.le (by positivity)
    _ = 8*8^b := by rw [mul_left_comm,←pow_add,Nat.sub_add_cancel u]

theorem recupera (e : Entrada x d) (u : d≤b) (h : b+1<N) :
    cifra x N (den b)=3^(b-d)*num x d := by
  obtain ⟨l,t⟩ := tamano e u
  have r : (8:ℤ)*8^b<8^N := by
    rw [←pow_succ']
    exact pow_lt_pow_right₀ (by decide) h
  exact (exacta (dilata e u N)).trans (Int.emod_eq_of_lt l.le (t.trans_lt r))

theorem reconoce (z : 0<x) (w : Sobra x (b+3) m) :
    cifra x (b+3+m) (den b)≤8*8^b ↔ ∃ d, Entrada x d ∧ d≤b := by
  constructor
  · intro l
    have g := (perpetua z (comun (acota ..).1 l) w (lee_cifra ..)).1
    obtain ⟨d,e,u,_⟩ := (exacto z).mp g
    exact ⟨d,e,u⟩
  rintro ⟨d,e,u⟩
  rw [recupera e u (by omega)]
  exact (tamano e u).2

theorem aparece (z : 0<x) (w : Sobra x (b+3) m) :
    (3^b*cifra x (b+3+m) 55)%8^(b+3+m)≤8*8^b ↔ ∃ d, Entrada x d ∧ d≤b := by
  rw [←cierra,reconoce z w]

theorem excluido (z : 0<x) (g : ¬LlegaA1 x) (w : Sobra x (b+3) m) :
    8*8^b<cifra x (b+3+m) (den b) :=
  lt_of_not_ge (fun h=>by
    obtain ⟨d,e,_⟩ := (reconoce z w).mp h
    exact g (llega e.1))

end CodexBComparacionQueRecuperaLaEntrada
#print axioms CodexBComparacionQueRecuperaLaEntrada.comun
#print axioms CodexBComparacionQueRecuperaLaEntrada.tamano
#print axioms CodexBComparacionQueRecuperaLaEntrada.recupera
#print axioms CodexBComparacionQueRecuperaLaEntrada.reconoce
#print axioms CodexBComparacionQueRecuperaLaEntrada.aparece
#print axioms CodexBComparacionQueRecuperaLaEntrada.excluido
