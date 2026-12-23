import CodexBCotaDosRelojes
import CodexBSeleccionEnCadaClase

/- Codex B · Se guardan los dos relojes como funciones completas.
   Aun consultando cualquier fecha y eligiendo la pregunta tras ver
   el tamaño de la muestra, la ley es la de una misma tabla límite. -/
namespace CodexBRelojesComoDatos
open Filter Topology Finset
open Salidas (iterar)
open CodexBRelojSinCota (vista)
open CodexBPrecioTecho (Pierde)
open CodexBModeloDelReloj (modelo misma)
open CodexBDosRelojesLibres (acierta)
open CodexBPeriodicas CodexBDatosPeriodicos CodexBLeyDeUnaTabla CodexBLeyUniformeDatos
open scoped Classical
attribute [local irreducible] Salidas.T iterar Reinicios.peso
variable {k N : ℕ} {ε : ℝ}

abbrev Par := (ℕ → Prop) × (ℕ → Prop)
def datos (x : ℕ) : Par := (vista x,Pierde x)
def tabla (K x : ℕ) : Par := (modelo K x,modelo K x)

theorem acuerdo {K x : ℕ} (h : acierta K x) : datos x=tabla K x := by
  exact Prod.ext h.2.1 h.2.2

theorem error (a : 0<k) (l : 2^(136*k)≤N) :
    cuenta (dif datos (tabla (52*k))) N*2^k≤866*N := by
  apply le_trans _ (CodexBCotaDosRelojes.uniforme a l)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x t
  obtain ⟨a,b⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨a,fun u=>b (acuerdo u)⟩

theorem costo (k : ℕ) (a : 0<k) : Ajuste datos (tabla (52*k)) ((866:ℝ)/2^k) := by
  refine (eventually_ge_atTop (2^(136*k))).mono ?_
  intro N h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast error a h

theorem finita (K : ℕ) : Tabla (6^K) (tabla K) := by
  intro i j t
  rw [tabla,tabla,misma t]

theorem ambos : Aproximable datos := by
  intro ε e
  obtain ⟨n,t⟩ := exists_nat_gt (866/ε)
  let k := n+1
  have a : 0<k := by unfold k;omega
  have b : (n:ℝ)<2^k := by
    exact_mod_cast (show n<2^k from (Nat.lt_succ_self n).trans Nat.lt_two_pow_self)
  have v : (866:ℝ)/2^k<ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ e).mp (t.trans b)
  refine ⟨_,_,by positivity,finita (52*k),?_⟩
  exact (costo k a).mono (fun N f=>f.trans (mul_le_mul_of_nonneg_right v.le (Nat.cast_nonneg N)))

theorem primero : Aproximable vista := aplica ambos Prod.fst
theorem segundo : Aproximable Pierde := aplica ambos Prod.snd

theorem predice {δ : (Par → Prop) → ℝ} (h : Ley datos δ) (a : 0<k)
    (A : Par → Prop) :
    |δ A-freq (tabla (52*k)) A (6^(52*k))| ≤ 2*(866:ℝ)/2^k := by
  rw [mul_div_assoc]
  exact margen (by positivity) (finita _) (by positivity) (costo k a) h A

end CodexBRelojesComoDatos

#print axioms CodexBRelojesComoDatos.error
#print axioms CodexBRelojesComoDatos.ambos
#print axioms CodexBRelojesComoDatos.primero
#print axioms CodexBRelojesComoDatos.segundo
#print axioms CodexBRelojesComoDatos.predice
