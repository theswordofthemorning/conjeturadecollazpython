import CodexBAvocetasDistinguirUnBitConUnSoloPasoDelRival

/- Codex B · R1873 · Avocetas. Salvo el tercer plazo propio y con al menos un paso del rival, una sola base hasta H determina el período mínimo común para cualquier plazo propio y todo plazo rival hasta H. -/
namespace CodexBAvocetasElPeriodoMinimoDeLosDosRelojes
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
open CodexBAvocetasDistinguirUnBitConUnSoloPasoDelRival (caben uno_cabe distinta_ruta escapada obliga)

theorem binario (s : Comun D K p) (l : 1≤K) (t : D≠3) : 2^D∣p := by
  rcases Nat.eq_zero_or_pos D with rfl|u
  · rw [pow_zero];exact one_dvd _
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  by_cases a : Pausa i
  · have v : 5≤ i := by
      by_contra! z
      interval_cases i <;> first | omega | exact (by revert a;decide +kernel)
    obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le (show 2≤ i by omega)
    rw [add_comm 2 r] at h
    subst i
    exact obliga (by omega : 3≤r) a s l
  exact sin_pausa s a

theorem conjunto (s : Comun D K p) (l : 1≤K) (t : D≠3)
    (h : Base n H) (v : K≤H) : vuelta D K∣p :=
  ((show Nat.Coprime 2 3 by decide).pow D (cupo K)).mul_dvd_of_dvd_of_dvd
    (binario s l t) (posee s h v)

theorem minimo_comun (l : 1≤K) (t : D≠3) (h : Base n H) (v : K≤H) :
    Comun D K p ↔ vuelta D K∣p :=
  ⟨fun s=>conjunto s l t h v,comun⟩

end CodexBAvocetasElPeriodoMinimoDeLosDosRelojes
#print axioms CodexBAvocetasElPeriodoMinimoDeLosDosRelojes.binario
#print axioms CodexBAvocetasElPeriodoMinimoDeLosDosRelojes.conjunto
#print axioms CodexBAvocetasElPeriodoMinimoDeLosDosRelojes.minimo_comun
