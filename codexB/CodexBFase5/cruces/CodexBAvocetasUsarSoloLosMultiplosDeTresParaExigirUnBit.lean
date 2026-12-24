import CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso

/- Codex B · R1869 · Avocetas. Cualquier perfil posible se realiza en un múltiplo de tres. Dos perfiles con igual prefijo que discrepen a un paso del socio obligan a conservar el último bit. -/
namespace CodexBAvocetasUsarSoloLosMultiplosDeTresParaExigirUnBit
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

theorem multiplo_tres {f : ℕ → ℕ} (h : Posible f d) :
    ∃n,∀i≤d,peso i (3*n)=f i := by
  obtain ⟨x,_,a⟩ := realiza h
  obtain ⟨c,_,r⟩ := abre (x+2) d
  have b : 3∣x+2^d*c := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨n,e⟩ := b
  have l : x≡3*n [MOD 2^d] := by
    rw [←e]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mpr
      (by rw [Nat.add_sub_cancel_left];exact dvd_mul_right ..)
  exact ⟨n,fun i t=>((decide_pesos.mp l) i t).symm.trans (a i t)⟩

theorem en_tres (h : Desde F p) : Desde (fun n=>F (3*n)) p := by
  obtain ⟨N,t⟩ := h
  refine ⟨N,fun n l=>?_⟩
  dsimp only
  rw [show 3*(n+p)=3*n+p+p+p by ring,t _ (by omega),t _ (by omega),t _ (by omega)]

theorem plazo_uno (D : ℕ) : Repite (fun n=>Gana (3*n) D 1) (2^D) := by
  intro n
  have t := todo (n:=3*n) (D:=D) (K:=1) le_rfl le_rfl 1
  rw [vuelta,show cupo 1=1 by decide +kernel,pow_one,mul_one,mul_comm (2^D) 3,←mul_add] at t
  exact t

theorem disco (h : ∀i≤d,peso i (3*x)=peso i (3*y)) : x≡y [MOD 2^d] :=
  Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 2 3 by decide).pow_left d) (mismo_resto h)

theorem exige_bit (t : Comun (d+1) K p) (v : 1≤K)
    (a : Gana (3*x) (d+1) 1) (b : ¬Gana (3*y) (d+1) 1)
    (h : ∀i≤d,peso i (3*x)=peso i (3*y)) : 2^(d+1)∣p :=
  forzoso (plazo_uno _) (en_tres (pasa t le_rfl v)) (disco h) a b

end CodexBAvocetasUsarSoloLosMultiplosDeTresParaExigirUnBit
#print axioms CodexBAvocetasUsarSoloLosMultiplosDeTresParaExigirUnBit.multiplo_tres
#print axioms CodexBAvocetasUsarSoloLosMultiplosDeTresParaExigirUnBit.en_tres
#print axioms CodexBAvocetasUsarSoloLosMultiplosDeTresParaExigirUnBit.plazo_uno
#print axioms CodexBAvocetasUsarSoloLosMultiplosDeTresParaExigirUnBit.disco
#print axioms CodexBAvocetasUsarSoloLosMultiplosDeTresParaExigirUnBit.exige_bit
