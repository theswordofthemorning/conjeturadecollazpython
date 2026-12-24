import CodexBAvocetasElMismoDestinoCertificaTodasLasHorasActivas

/- Codex B · R1865 · Avocetas. Si una respuesta tiene período potencia de un primo y cambia al tocar sólo el último dígito, esa potencia divide cualquier período eventual. -/
namespace CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo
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

def Repite (F : ℕ → Prop) (p : ℕ) := ∀n,F (n+p) ↔ F n
def Desde (F : ℕ → Prop) (p : ℕ) := ∃N,∀n,N≤n → (F (n+p) ↔ F n)

theorem multiplo (t : Repite F p) (q : ℕ) : Repite F (p*q) := by
  intro n
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ,←add_assoc,t _,ih]

theorem residuo (t : Repite F p) (v : Repite F q) : Repite F (q%p) := by
  intro n
  rw [←multiplo t (q/p) (n+q%p),add_assoc,Nat.mod_add_div,v n]

theorem divide (t : Repite F p) (v : Repite F q) : Repite F (Nat.gcd p q) := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    rcases Nat.eq_zero_or_pos p with rfl|l
    · simpa only [Nat.gcd_zero_left] using v
    rw [Nat.gcd_rec]
    exact ih _ (Nat.mod_lt _ l) (residuo t v) t

theorem transforma (t : Repite F L) (u : 0<L) (v : Desde F p) : Repite F p := by
  obtain ⟨N,a⟩ := v
  have z : N≤L*N := Nat.le_mul_of_pos_left _ u
  intro n
  rw [←multiplo t N (n+p),←multiplo t N n,show n+p+L*N=n+L*N+p by omega,a _ (by omega)]

theorem necesario (a : Nat.Prime r) (t : Repite F (r^(b+1)))
    (v : Desde F p) (w : F (n+r^b*c)) (z : ¬F n) : r^(b+1)∣p := by
  have h := divide t (transforma t (pow_pos a.pos _) v)
  obtain ⟨j,l,q⟩ := (Nat.dvd_prime_pow a).mp (Nat.gcd_dvd_left (r^(b+1)) p)
  rcases l.eq_or_lt with e|e
  · have d := Nat.gcd_dvd_right (r^(b+1)) p
    rw [q,e] at d
    exact d
  have u : r^j∣r^b*c := dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : j≤b)) _
  obtain ⟨s,y⟩ := u
  rw [q] at h
  rw [y,multiplo h s n] at w
  exact (z w).elim

end CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo
#print axioms CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo.multiplo
#print axioms CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo.residuo
#print axioms CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo.divide
#print axioms CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo.transforma
#print axioms CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo.necesario
