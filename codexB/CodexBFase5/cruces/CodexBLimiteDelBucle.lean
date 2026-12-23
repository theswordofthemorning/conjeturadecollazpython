import CodexBVueltaDeUves

/- Codex B · La separación del primer par de uniones fija el número
   exacto de copias. Una periodicidad infinita de etiquetas ya es
   periodicidad de los enteros, desde la misma posición. -/
namespace CodexBLimiteDelBucle
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBResiduoDeLaUve
open CodexBRelojDeMarcas (reloj cotas)
open CodexBCongruenciaDeTramos (distancia)
open CodexBVueltaDeUves
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w d n : ℕ}
set_option maxHeartbeats 1050000

noncomputable def hueco (w d : ℕ) := Nat.dist (punta w) (punta (sigue^[d] w))
noncomputable def tope (w d : ℕ) := padicValNat 2 (hueco w d/M)/reloj w d

theorem divide (p : viajero w) :
    Vueltas w d n ↔ M*2^(n*reloj w d)∣hueco w d := by
  rw [formula p,distancia];rfl

theorem positivo (p : viajero w) (e : sigue^[d] w≠w) : 0<hueco w d := by
  have r : punta w≠punta (sigue^[d] w) :=
    fun h=>e (inyectiva (CodexBRedFuncional.mantiene p d).1 p h.symm)
  unfold hueco
  rcases le_total (punta w) (punta (sigue^[d] w)) with l|l
  · rw [Nat.dist_eq_sub_of_le l];omega
  rw [Nat.dist_comm,Nat.dist_eq_sub_of_le l];omega

theorem exactas (p : viajero w) (l : 0<d) (a : Vueltas w d 0) (e : sigue^[d] w≠w) :
    Vueltas w d n ↔ n≤tope w d := by
  have b := (divide p).mp a
  rw [zero_mul,pow_zero,mul_one] at b
  have v : hueco w d/M≠0 :=
    (Nat.div_pos (Nat.le_of_dvd (positivo p e) b) (by unfold M;positivity)).ne'
  rw [divide p,←Nat.dvd_div_iff_mul_dvd b,Nat.pow_dvd_iff_le_padicValNat (by decide) v,
    tope,Nat.le_div_iff_mul_le (l.trans_le (cotas p d).1)]

theorem decide_ciclo (p : viajero w) (a : Vueltas w d n)
    (b : hueco w d<M*2^(n*reloj w d)) : sigue^[d] w=w := by
  by_contra e
  exact b.not_ge (Nat.le_of_dvd (positivo p e) ((divide p).mp a))

theorem infinito (p : viajero w) (l : 0<d) :
    (∀ n, Vueltas w d n) ↔ sigue^[d] w=w := by
  constructor
  · intro a
    by_contra e
    exact (Nat.lt_succ_self (tope w d)).not_ge ((exactas p l (a 0) e).mp (a (tope w d+1)))
  intro e n
  rw [Vueltas,e]
  exact fun _ _=>rfl

theorem periodo (p : viajero w) (l : 0<d) :
    (∀ i, uve (sigue^[i] w)=uve (sigue^[i+d] w)) ↔ sigue^[d] w=w := by
  rw [←infinito p l]
  exact ⟨fun h n=>lectura.mpr (fun i _=>h i),fun h i=>lectura.mp (h i) i (Nat.le_mul_of_pos_right _ l)⟩

theorem breve (p : viajero w) (l : 0<d) (r : d≤81)
    (a : ∀ i, uve (sigue^[i] w)=uve (sigue^[i+d] w)) : w=159 :=
  CodexBFugaEnLaRed.breve p l r ((periodo p l).mp a)

end CodexBLimiteDelBucle
#print axioms CodexBLimiteDelBucle.divide
#print axioms CodexBLimiteDelBucle.exactas
#print axioms CodexBLimiteDelBucle.decide_ciclo
#print axioms CodexBLimiteDelBucle.infinito
#print axioms CodexBLimiteDelBucle.periodo
#print axioms CodexBLimiteDelBucle.breve
