import CodexBAvocetasUsarSoloLosMultiplosDeTresParaExigirUnBit

/- Codex B · R1870 · Avocetas. Un rival de un paso no puede llegar pronto a una ruta de pendiente superior a tres medios. Sí puede hacerlo en un destino dos módulo tres por debajo de esa pendiente. -/
namespace CodexBAvocetasGanarConUnSoloPasoDesdeUnMenor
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

theorem alto_primero (h : peso 1 n=1) : ¬Mejor n 1 1 := by
  rintro ⟨x,e,z⟩
  rw [h] at z
  have a : n%2=1 := by simpa [peso] using h
  have b : x%2=1 := by
    by_contra! v
    rw [show peso 1 x=0 by simp [peso,show x%2=0 by omega]] at z
    norm_num at z
  have g : x=n := by
    simp only [iterar] at e
    rw [T,T] at e
    split at e <;> split at e <;> omega
  subst x
  rw [h] at z
  omega

theorem cero_uno (n : ℕ) : ¬Mejor (3*n) 0 1 := by
  rintro ⟨x,e,z⟩
  have u : x%2=0 := by
    simp only [iterar] at e
    rw [T] at e
    split at e <;> omega
  simp [peso,u] at z

theorem ninguno (h : peso 1 (3*n)=1)
    (a : ∀i,2≤ i → i≤D → 3*2^i<2*3^peso i (3*n)) : ¬Gana (3*n) D 1 := by
  rintro ⟨i,l,k,p,q⟩
  rcases Nat.eq_zero_or_pos k with rfl|r
  · have t := (mejor_cero ..).mp q
    rcases Nat.eq_zero_or_pos i with rfl|u
    · simp [peso] at t
    rcases eq_or_lt_of_le (show 1≤ i by omega) with e|e
    · rw [←e,h] at t;omega
    have := a i e l
    omega
  rw [show k=1 by omega] at q
  rcases Nat.eq_zero_or_pos i with rfl|u
  · exact cero_uno _ q
  rcases eq_or_lt_of_le (show 1≤ i by omega) with e|e
  · rw [←e] at q;exact alto_primero h q
  obtain ⟨x,_,v⟩ := q
  have b : 2*3^peso i (3*n)≤2^i*3^peso 1 x :=
    v.elim le_of_lt fun z=>z.1.le
  have g : 3^peso 1 x≤3 := Nat.pow_le_pow_right (by decide : 0<3) (pocos 1 x) |>.trans (by decide)
  have r := b.trans (Nat.mul_le_mul_left _ g)
  exact (a i e l).not_ge (by omega)

theorem uno_llega (a : iterar d n%3=2) (b : 2*3^peso d n<3*2^d) :
    Gana n d 1 := by
  obtain ⟨x,l,t⟩ := entra a
  refine ⟨d,le_rfl,1,le_rfl,x,by simpa only [iterar] using t,Or.inl ?_⟩
  rw [show peso 1 x=1 by simp [peso,l],pow_one,pow_one,mul_comm _ (3:ℕ)]
  exact b

end CodexBAvocetasGanarConUnSoloPasoDesdeUnMenor
#print axioms CodexBAvocetasGanarConUnSoloPasoDesdeUnMenor.alto_primero
#print axioms CodexBAvocetasGanarConUnSoloPasoDesdeUnMenor.cero_uno
#print axioms CodexBAvocetasGanarConUnSoloPasoDesdeUnMenor.ninguno
#print axioms CodexBAvocetasGanarConUnSoloPasoDesdeUnMenor.uno_llega
