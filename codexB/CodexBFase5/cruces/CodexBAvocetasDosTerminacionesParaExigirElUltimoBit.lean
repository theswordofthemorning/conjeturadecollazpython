import CodexBAvocetasGanarConUnSoloPasoDesdeUnMenor

/- Codex B · R1871 · Avocetas. Un prefijo con todos los impares al principio admite las terminaciones cien y ciento uno. La primera produce un destino dos módulo tres. -/
namespace CodexBAvocetasDosTerminacionesParaExigirElUltimoBit
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente Ras existe)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa distinta estricto)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Gana Mejor decide_rectangulo)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa iguala)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo ultima le_ultima activa_ultima exacta)
open CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible (vuelta todo)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base alterna abre entra)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite Desde multiplo divide transforma necesario)
open CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero (exacto_cero)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {F : ℕ → Prop}
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun comun pasa posee forzoso)
open CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso (mejor_cero baja perfil_cero sin_pausa)
open CodexBAvocetasUsarSoloLosMultiplosDeTresParaExigirUnBit (multiplo_tres en_tres plazo_uno disco exige_bit)
open CodexBAvocetasGanarConUnSoloPasoDesdeUnMenor (alto_primero cero_uno ninguno uno_llega)

def final (r b e i : ℕ) := min i b+(if r< i then 1 else 0)+(if r+2< i then e else 0)

theorem posible (a : b≤r) (t : e≤1) : Posible (final r b e) (r+3) := by
  refine ⟨by simp [final],fun i l=>?_⟩
  unfold final
  split_ifs <;> omega

theorem destino (a : b≤r) (v : ∀i≤r+3,peso i n=final r b 0 i) :
    iterar (r+3) n%3=2 := by
  have f : peso r n=b := by rw [v _ (by omega)];unfold final;split_ifs <;> omega
  have g : peso (r+1) n=b+1 := by rw [v _ (by omega)];unfold final;split_ifs <;> omega
  have h : peso (r+2) n=b+1 := by rw [v _ (by omega)];unfold final;split_ifs <;> omega
  have j : peso (r+3) n=b+1 := by rw [v _ (by omega)];unfold final;split_ifs <;> omega
  have paso_final (i : ℕ) : iterar (i+1) n=T (iterar i n) := by rw [sumar];simp only [iterar]
  have t := partes r n
  have u := partes (r+1) n
  have l := partes (r+2) n
  rw [g,f] at t
  rw [show r+1+1=r+2 by omega,h,g] at u
  rw [show r+2+1=r+3 by omega,j,h] at l
  have m : iterar (r+1) n=(3*iterar r n+1)/2 := by
    rw [paso_final,T];split <;> omega
  have w : iterar (r+2) n=iterar (r+1) n/2 := by
    rw [paso_final,T];split <;> omega
  rw [paso_final,T]
  split <;> omega

theorem recto (t : 2≤ i) : 3*2^i<2*3^i := by
  induction i,t using Nat.le_induction with
  | base => decide
  | succ i h ih =>
    rw [pow_succ,pow_succ]
    omega

end CodexBAvocetasDosTerminacionesParaExigirElUltimoBit
#print axioms CodexBAvocetasDosTerminacionesParaExigirElUltimoBit.posible
#print axioms CodexBAvocetasDosTerminacionesParaExigirElUltimoBit.destino
#print axioms CodexBAvocetasDosTerminacionesParaExigirElUltimoBit.recto
