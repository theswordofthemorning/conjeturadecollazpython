import CodexBMezclaTernaria
import CodexBRelojesComoDatos

/- Codex B · Para releer el pasado del reloj libre hasta j bastan,
   en densidad, tritos del índice de la progresión con j bits fijos.
   No hace falta mirar ningún bit nuevo. Ambos relojes a la vez. -/
namespace CodexBHistoriaEnTritos
open Filter Topology
open Reinicios (peso alzar)
open CodexBResiduoTrazo (modulo)
open CodexBSeisElevado (Precio Fisica paso mueve)
open CodexBModeloDelReloj (modelo fija misma)
open CodexBRelojesComoDatos (Par datos tabla costo)
open CodexBDatosPeriodicos (Ajuste Tabla dif sube)
open CodexBPeriodicas (cuenta)
open CodexBMezclaTernaria (Ternario)
attribute [local irreducible] Salidas.T Salidas.iterar peso
variable {i j x K r h t z : ℕ} {ε : ℝ}
set_option maxHeartbeats 1350000

theorem traslada (a : 0<x) (l : i≤K) (n : ℕ) :
    Precio x i K ↔ Precio (x+paso x i K*n) i K := by
  have p : paso x i K=paso (x+paso x i K*n) i K := by
    simp only [paso,mul_assoc,(alzar _ _ _).2]
  rw [mueve a l (by omega : K<3*(n+(K+1))),
      mueve (show 0<x+paso x i K*n by omega) l (by omega : K<3*(K+1)),←p,
      mul_add,add_assoc]

theorem salto (x K n : ℕ) (u : i≤j) (h : ℕ) :
    modelo K x i ↔ modelo K (x+modulo j (h+K)*n) i := by
  let y := x+6^K
  have a : 0<y := by unfold y;positivity
  have e : modelo K x=modelo K y := misma (by
    show x%6^K=(x+6^K)%6^K
    simp)
  let m := min i K
  have l : m≤K := min_le_right _ _
  have b : m≤j := (min_le_left _ _).trans u
  have f : modelo K (x+modulo j (h+K)*n) i=modelo K (y+modulo j (h+K)*n) m := by
    rw [CodexBModeloDelReloj.tope i K (x+_),misma (show (x+modulo j (h+K)*n) ≡
      y+modulo j (h+K)*n [MOD 6^K] from
        (show x ≡ y [MOD 6^K] by change x%6^K=(x+6^K)%6^K;simp).add_right _)]
  have d : paso y m K ∣ modulo j (h+K) := by
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ b) (Nat.pow_dvd_pow _ (by omega))
  obtain ⟨c,w⟩ := d
  rw [e,f,CodexBModeloDelReloj.tope i K y,fija a l,fija (by omega) l,w,mul_assoc]
  exact traslada a l _

abbrev Historia := ℕ → Prop × Prop

def lee (j : ℕ) (v : Par) : Historia := fun i=>(v.1 (min i j),v.2 (min i j))
def historia (r j h t : ℕ) := lee j (datos (r+modulo j h*t))
def parcial (r j h K t : ℕ) := lee j (tabla K (r+modulo j h*t))

theorem serie (r j h K t n : ℕ) :
    parcial r j h K t=parcial r j h K (t+3^K*n) := by
  funext i
  have e : r+modulo j h*(t+3^K*n)=r+modulo j h*t+modulo j (h+K)*n := by
    rw [modulo,modulo,pow_add];ring
  have v := propext (salto (r+modulo j h*t) K n (min_le_right i j) h)
  simp only [parcial,lee,tabla,e,v]

theorem repite (r j h K : ℕ) : Tabla (3^K) (parcial r j h K) := by
  have v (t : ℕ) : parcial r j h K (t%3^K)=parcial r j h K t := by
    simpa only [Nat.mod_add_div] using serie r j h K (t%3^K) (t/3^K)
  intro t z q
  rw [←v t,←v z,show t%3^K=z%3^K from q]

theorem margen (r j h : ℕ) (l : 0<ε)
    (a : Ajuste datos (tabla K) (ε/((r:ℝ)+modulo j h))) :
    Ajuste (historia r j h) (parcial r j h K) ε := by
  have p : 0<modulo j h := by unfold modulo;positivity
  have q : 0<(r:ℝ)+modulo j h := by positivity
  obtain ⟨n,d⟩ := eventually_atTop.mp a
  refine eventually_atTop.mpr ⟨n+1,fun N m=>?_⟩
  have w : N≤modulo j h*N := Nat.le_mul_of_pos_left _ p
  have t : 0<N := by omega
  have v : r+modulo j h*N≤(r+modulo j h)*N := by
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right r t) _
  have g : cuenta (dif (historia r j h) (parcial r j h K)) N≤
      cuenta (dif datos (tabla K)) (r+modulo j h*N) := by
    apply le_trans _ (CodexBDatosEnFilas.fila _ r p N)
    exact sube (fun _ u e=>u (congrArg (lee j) e)) N
  calc
    _ ≤ _ := Nat.cast_le.mpr g
    _ ≤ _ := d _ (by omega)
    _ ≤ ε/((r:ℝ)+modulo j h)*(((r:ℝ)+modulo j h)*N) := mul_le_mul_of_nonneg_left
      (by exact_mod_cast v) (by positivity)
    _ = _ := by rw [←mul_assoc,div_mul_cancel₀ _ q.ne']

theorem pasado (r j h : ℕ) : Ternario (historia r j h) := by
  intro ε e
  have p : 0<modulo j h := by unfold modulo;positivity
  let v := ε/((r:ℝ)+modulo j h)
  have q : 0<v := by unfold v;positivity
  obtain ⟨n,t⟩ := exists_nat_gt (866/v)
  let k := n+1
  have a : 0<k := by unfold k;omega
  have b : (n:ℝ)<2^k := by
    exact_mod_cast (show n<2^k from (Nat.lt_succ_self n).trans Nat.lt_two_pow_self)
  have g : (866:ℝ)/2^k<v := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ q).mp (t.trans b)
  refine ⟨_,_,repite r j h (52*k),margen r j h e ?_⟩
  exact (costo k a).mono (fun N f=>f.trans (mul_le_mul_of_nonneg_right g.le (Nat.cast_nonneg N)))

end CodexBHistoriaEnTritos
#print axioms CodexBHistoriaEnTritos.traslada
#print axioms CodexBHistoriaEnTritos.salto
#print axioms CodexBHistoriaEnTritos.repite
#print axioms CodexBHistoriaEnTritos.pasado
