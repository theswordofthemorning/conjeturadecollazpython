import CodexBAvocetasDosTerminacionesParaExigirElUltimoBit

/- Codex B · R1872 · Avocetas. Si la guía acaba en pausa desde seis pasos, dos múltiplos de tres con el mismo prefijo discrepan para el plazo rival uno. Todo período común necesita los D bits. -/
namespace CodexBAvocetasDistinguirUnBitConUnSoloPasoDelRival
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
open CodexBAvocetasDosTerminacionesParaExigirElUltimoBit (final posible destino recto)

theorem caben (a : 3≤r) : 2^(r+3)≤3^(r+1) := by
  induction r,a using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [pow_succ 2 (r+3),pow_succ 3 (r+1)]
    omega

theorem uno_cabe (a : 3≤r) (t : Pausa (r+2)) :
    ∃b,1≤b ∧ b≤r ∧ 2^(r+3)≤3^(b+1) ∧ 2*3^(b+1)<3*2^(r+3) := by
  have v : minimo (r+3)≤r+1 := minimo_le.mpr (caben a)
  have u := piso (r+3)
  have z : 2≤minimo (r+3) := by
    have g := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤r+3 by omega)
    by_contra! e
    have l := Nat.pow_le_pow_right (by decide : 0<3) (show minimo (r+3)≤1 by omega)
    omega
  obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : minimo (r+3)≠0)
  change minimo (r+3)=b+1 at e
  refine ⟨b,by omega,by omega,by rwa [←e],?_⟩
  rw [←e,t,pow_succ 2 (r+2)]
  have := estricto (r+2)
  omega

theorem distinta_ruta (a : b≤r) (h : 2^(r+3)≤3^(b+1))
    (v : ∀i≤r+3,peso i n=final r b 1 i) (l : 2≤ i) (u : i≤r+3) :
    3*2^i<2*3^peso i n := by
  have pos_i : 0<2^i := by positivity
  rw [v i u]
  rcases le_or_gt i b with t|t
  · rw [show final r b 1 i=i by unfold final;split_ifs <;> omega]
    exact recto l
  rcases le_or_gt i r with f|f
  · rw [show final r b 1 i=b by unfold final;split_ifs <;> omega]
    have p := Nat.pow_le_pow_right (by decide : 0<2) f
    rw [pow_add 2,pow_succ 3] at h
    omega
  rcases le_or_gt i (r+2) with z|z
  · rw [show final r b 1 i=b+1 by unfold final;split_ifs <;> omega]
    have p := Nat.pow_le_pow_right (by decide : 0<2) z
    rw [pow_succ 2 (r+2)] at h
    omega
  rw [show final r b 1 i=b+2 by unfold final;split_ifs <;> omega,pow_succ 3 (b+1)]
  have p := Nat.pow_le_pow_right (by decide : 0<2) u
  omega

theorem escapada (a : 3≤r) (w : 1≤b) (t : b≤r) (h : 2^(r+3)≤3^(b+1))
    (v : ∀i≤r+3,peso i (3*y)=final r b 1 i) : ¬Gana (3*y) (r+3) 1 := by
  apply ninguno _ (fun i l u=>distinta_ruta t h v l u)
  rw [v _ (by omega)]
  unfold final
  split_ifs <;> omega

theorem obliga (a : 3≤r) (t : Pausa (r+2)) (s : Comun (r+3) K p) (l : 1≤K) :
    2^(r+3)∣p := by
  obtain ⟨b,w,h,q,u⟩ := uno_cabe a t
  obtain ⟨x,f⟩ := multiplo_tres (posible h (by decide : 0≤1))
  obtain ⟨y,g⟩ := multiplo_tres (posible h (le_refl 1))
  have z := destino h f
  have j : peso (r+3) (3*x)=b+1 := by
    rw [f _ le_rfl];unfold final;split_ifs <;> omega
  have v := uno_llega z (by rw [j];exact u)
  apply exige_bit s l v (escapada a w h q g)
  intro i o
  rw [f i (by omega),g i (by omega)]
  unfold final
  split_ifs <;> omega

end CodexBAvocetasDistinguirUnBitConUnSoloPasoDelRival
#print axioms CodexBAvocetasDistinguirUnBitConUnSoloPasoDelRival.caben
#print axioms CodexBAvocetasDistinguirUnBitConUnSoloPasoDelRival.uno_cabe
#print axioms CodexBAvocetasDistinguirUnBitConUnSoloPasoDelRival.distinta_ruta
#print axioms CodexBAvocetasDistinguirUnBitConUnSoloPasoDelRival.escapada
#print axioms CodexBAvocetasDistinguirUnBitConUnSoloPasoDelRival.obliga
