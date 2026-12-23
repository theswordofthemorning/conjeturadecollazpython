import CodexBCongruenciaDeTramos

/- Codex B · Un bloque de d aristas que vuelve a la etiqueta inicial.
   Vueltas w d n significa que se observan al menos n+1 copias.
   No se presupone el periodo de los dos relojes. -/
namespace CodexBVueltaDeUves
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (corte cita sigue punta enlaza)
open CodexBResiduoDeLaUve
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves
open CodexBCongruenciaDeTramos
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x d m n : ℕ}
set_option maxHeartbeats 1350000

def Vueltas (w d n : ℕ) := Trazo w (sigue^[d] w) (n*d)

theorem lectura : Vueltas w d n ↔ ∀ i≤n*d, uve (sigue^[i] w)=uve (sigue^[i+d] w) := by
  simp only [Vueltas,Trazo,Function.iterate_add_apply]

theorem una : Vueltas w d 0 ↔ uve w=uve (sigue^[d] w) := by
  rw [lectura,zero_mul]
  simp

theorem antes (h : Vueltas w d n) (a : m≤n) : Vueltas w d m :=
  recorta h (Nat.mul_le_mul_right _ a)

theorem suma (w i j : ℕ) : reloj w (i+j)=reloj w i+reloj (sigue^[i] w) j := by
  induction i generalizing w with
  | zero => rw [zero_add,reloj,zero_add];rfl
  | succ i ih =>
    rw [Nat.succ_add,reloj,ih,reloj,Function.iterate_succ_apply,add_assoc]

theorem tiempo (p : viajero w) (h : Vueltas w d n) :
    reloj w ((n+1)*d)=(n+1)*reloj w d := by
  induction n with
  | zero => rw [zero_add,one_mul,one_mul]
  | succ n ih =>
    have a := (relojes p (CodexBRedFuncional.mantiene p d).1 h).1
    rw [Nat.succ_mul,add_comm _ d,suma,←a,ih (antes h (by omega)),Nat.succ_mul (n+1),add_comm]

theorem prueba (p : viajero w) :
    Vueltas w d n ↔ Trazo w (sigue^[d] w) (n*d) ∧ reloj w (n*d)=n*reloj w d := by
  refine ⟨fun h=>⟨h,?_⟩,fun h=>h.1⟩
  cases n with
  | zero => rw [zero_mul,zero_mul,reloj]
  | succ n => exact tiempo p (antes h (by omega))

theorem formula (p : viajero w) :
    Vueltas w d n ↔ punta w ≡ punta (sigue^[d] w) [MOD M*2^(n*reloj w d)] := by
  have q := (CodexBRedFuncional.mantiene p d).1
  constructor
  · intro h
    rw [←((prueba p).mp h).2]
    exact (puntas p q).mp h
  induction n with
  | zero =>
    rw [una,zero_mul,pow_zero,mul_one]
    exact fun e=>e
  | succ n ih =>
    intro e
    have a := ih (Nat.ModEq.of_dvd (Nat.mul_dvd_mul_left _
      (Nat.pow_dvd_pow _ (Nat.mul_le_mul_right _ (Nat.le_succ n)))) e)
    rw [←tiempo p a] at e
    exact (puntas p q).mpr e

theorem origen (p : viajero w) :
    Vueltas w d n ↔ w ≡ sigue^[d] w [MOD escala w*2^(n*reloj w d)] := by
  have q := (CodexBRedFuncional.mantiene p d).1
  constructor
  · intro h
    rw [←((prueba p).mp h).2]
    exact (vertices p q).mp h
  induction n with
  | zero =>
    simp only [Vueltas,zero_mul,vertices p q,reloj,imp_self]
  | succ n ih =>
    intro e
    have a := ih (Nat.ModEq.of_dvd (Nat.mul_dvd_mul_left _
      (Nat.pow_dvd_pow _ (Nat.mul_le_mul_right _ (Nat.le_succ n)))) e)
    rw [←tiempo p a] at e
    exact (vertices p q).mpr e

end CodexBVueltaDeUves
#print axioms CodexBVueltaDeUves.lectura
#print axioms CodexBVueltaDeUves.tiempo
#print axioms CodexBVueltaDeUves.formula
#print axioms CodexBVueltaDeUves.origen
