import CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo

/- Codex B · R1866 · Avocetas. Un destino que cumple la prueba de la rama inversa fija el menor período eventual de cada pregunta en la fecha propia cero hasta ese horizonte. -/
namespace CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Gana Mejor)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero)
open CodexBAvocetasUnSoloPesoParaElRivalMasRapido (cotas)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasSoloCuentanLosTritosDelRetraso (tritos mon)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso fecha)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios (cabe)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa iguala)
open CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva (tarde)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo ultima le_ultima activa_ultima exacta)
open CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible (vuelta misma_fecha)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasElPrimerRivalDelPropioDestino (positiva estricta menor relacion real_cero)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base alterna abre entra trito)
open CodexBAvocetasElMismoDestinoCertificaTodasLasHorasActivas (anterior conserva estrena primera_hora)
variable {F : ℕ → Prop}
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite Desde multiplo residuo divide transforma necesario)

theorem cero_permite (n K : ℕ) : Dentro n 0 K ↔ Realiza n 0 K := by
  simp [Dentro,Realiza]

theorem turno (K : ℕ) : Repite (fun n=>Busca n 0 K) (3^cupo K) := by
  intro n
  have t := misma_fecha (n:=n) (d:=0) (D:=0) (K:=K) (g:=K) le_rfl (by omega) 1
  rw [vuelta,pow_zero,one_mul,mul_one] at t
  exact t

theorem obligatorio (h : Base n H) (a : K≤H)
    (v : Desde (fun m=>Busca m 0 K) p) : 3^cupo K∣p := by
  have t := turno K
  rcases Nat.eq_zero_or_pos (ultima K) with e|l
  · rw [cupo,e,show minimo 0=0 by decide +kernel,pow_zero];exact one_dvd _
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have r := le_ultima K
  have y := activa_ultima K
  rw [e] at r y
  obtain ⟨b,c,u,_,_,⟨j,l,m⟩,_⟩ := estrena h (r.trans a) y
  rw [cupo,e,u] at t ⊢
  refine necesario (n:=n) (c:=c) Nat.prime_three t v ⟨j,l.trans r,m⟩ ?_
  rintro ⟨k,d,z⟩
  exact h.1 ⟨k,d.trans a,z⟩

theorem real_larga (K p : ℕ) :
    Desde (fun n=>Dentro n 0 K) p ↔ Desde (fun n=>Busca n 0 K) p := by
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N+K*2^K+1,fun n l=>?_⟩
    have e := h n (by omega)
    dsimp only at e ⊢
    rwa [cero_permite,cero_permite,real_cero (by omega : K*2^K<n+p),
      real_cero (by omega : K*2^K<n)] at e
  rintro ⟨N,h⟩
  refine ⟨N+K*2^K+1,fun n l=>?_⟩
  dsimp only
  rw [cero_permite,cero_permite,real_cero (by omega : K*2^K<n+p),real_cero (by omega : K*2^K<n)]
  exact h n (by omega)

theorem exacto_cero (h : Base n H) (a : K≤H) :
    Desde (fun m=>Dentro m 0 K) p ↔ 3^cupo K∣p := by
  rw [real_larga]
  refine ⟨obligatorio h a,?_⟩
  rintro ⟨c,rfl⟩
  exact ⟨0,fun m _=>multiplo (turno K) c m⟩

end CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero
#print axioms CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero.cero_permite
#print axioms CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero.turno
#print axioms CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero.obligatorio
#print axioms CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero.real_larga
#print axioms CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero.exacto_cero
