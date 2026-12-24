import CodexBAvocetasDesdeVeintidosSeNecesitaElTercerBit

/- Codex B · R1876 · Avocetas. Un control inverso de tres impares demuestra que no se llega a dos veces menos uno módulo veintisiete con sólo cinco pares junto a esos impares. -/
namespace CodexBAvocetasLaRamaRivalEnLosUltimosTresImpares
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa distinta)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno no_juntas)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Gana Mejor decide_rectangulo)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas)
open CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas (examina primera)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo)
open CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible (vuelta todo)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite Desde)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun comun pasa posee forzoso)
open CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso (mejor_cero baja sin_pausa)
open CodexBAvocetasElPeriodoMinimoDeLosDosRelojes (binario)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {F : ℕ → Prop}
open CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos (positiva negativa testigo tercero)
open CodexBAvocetasDesdeVeintidosSeNecesitaElTercerBit (escala tercer_bit)

def regreso : ℕ → ℕ → ℕ → Bool
  | _,0,_ => true
  | 0,_+1,_ => false
  | t+1,j+1,r => regreso t (j+1) (2*r) ||
      (decide (r%3=2) && regreso t j ((2*r-1)/3))

theorem huella (a : j≤peso k x) (h : k+j≤t+peso k x)
    (e : iterar k x=r+3^j*q) : regreso t j r=true := by
  induction k generalizing t j r q with
  | zero =>
    rw [peso] at a
    rw [show j=0 by omega]
    cases t <;> rfl
  | succ k ih =>
    rcases Nat.eq_zero_or_pos j with rfl|u
    · cases t <;> rfl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
    have c := pocos (k+1) x
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    rw [partes] at a h
    have b : T (iterar k x)=r+3^(j+1)*q := by
      rw [sumar] at e
      simpa only [iterar] using e
    rw [regreso,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rw [T] at b
    split at b
    next y =>
      left
      apply ih (q:=2*q) (by omega) (by omega)
      rw [←mul_assoc,mul_comm _ 2,mul_assoc]
      omega
    next y =>
      right
      rw [pow_succ,mul_assoc,mul_left_comm (3^j)] at b
      refine ⟨by omega,ih (q:=2*q) (by omega) (by omega) ?_⟩
      rw [←mul_assoc,mul_comm (3^j) 2,mul_assoc]
      omega

theorem tres_impares : regreso 8 3 52=false ∧ regreso 9 3 52=true := by
  decide +kernel

end CodexBAvocetasLaRamaRivalEnLosUltimosTresImpares
#print axioms CodexBAvocetasLaRamaRivalEnLosUltimosTresImpares.huella
#print axioms CodexBAvocetasLaRamaRivalEnLosUltimosTresImpares.tres_impares
