import CodexBLimiteDelBucle
import CodexBUnRestoBinario

/- Codex B · Dado cualquier dibujo cerrado, las copias que dan
   n+1 vueltas forman una sola clase en el parámetro. Hay
   progresiones enteras que rompen la siguiente vuelta. -/
namespace CodexBCuantasVueltas
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBResiduoDeLaUve
open CodexBRelojDeMarcas (reloj cotas)
open CodexBCongruenciaDeTramos (positiva)
open CodexBTramosDeUves
open CodexBVueltaDeUves
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w d n L : ℕ}
set_option maxHeartbeats 1500000

noncomputable def copia (w d b : ℕ) := eleva w (2^reloj w d*b)
def Justas (w d n : ℕ) := Vueltas w d n ∧ ¬Vueltas w d (n+1)

theorem viaja (p : viajero w) (d b : ℕ) : viajero (copia w d b) := mantiene p _

theorem clase (p : viajero w) (l : 0<d) (a : Vueltas w d 0) (n : ℕ) :
    ∃ r<2^(n*reloj w d), ∀ b, Vueltas (copia w d b) d n ↔ b ≡ r [MOD 2^(n*reloj w d)] := by
  have g := (origen p).mp a
  rw [zero_mul,pow_zero,mul_one] at g
  have f := (CodexBDeUveAUve.datos p (CodexBRedFuncional.mantiene p d).1 (una.mp a)).2.2.2.2
  obtain ⟨r,h,u⟩ := CodexBUnRestoBinario.clase (positiva w) g (l.trans_le (cotas p d).1)
    (total w d) (n*reloj w d)
  refine ⟨r,h,fun b=>?_⟩
  have q := viaja p d b
  have y : Trazo w (copia w d b) d := (realiza p d b).1
  have z := (CodexBDeUveAUve.datos p q (inicio y)).2.2.2.2
  rw [origen q,←(relojes p q y).1,←z,copia,(realiza p d b).2,eleva,eleva,←f]
  exact u b

theorem rompe (l : 0<L) (n r t : ℕ) :
    let b := r+2^(n*L)+2^(n*L+1)*t
    b ≡ r [MOD 2^(n*L)] ∧ ¬b ≡ r [MOD 2^((n+1)*L)] := by
  dsimp only
  have h : r+2^(n*L)+2^(n*L+1)*t=r+2^(n*L)*(1+2*t) := by rw [pow_succ];ring
  rw [h]
  refine ⟨Nat.add_mul_mod_self_left _ _ _,?_⟩
  intro e
  have b := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2
    (show n*L+1≤(n+1)*L by rw [Nat.succ_mul];omega)) e.symm
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left,pow_succ] at b
  have h := Nat.dvd_of_mul_dvd_mul_left (by positivity) b
  omega

theorem elige (p : viajero w) (l : 0<d) (a : Vueltas w d 0) (n : ℕ) :
    ∃ b, ∀ t, Justas (copia w d (b+2^(n*reloj w d+1)*t)) d n := by
  obtain ⟨r,_,f⟩ := clase p l a (n+1)
  obtain ⟨s,_,g⟩ := clase p l a n
  have t := (g r).mp (antes ((f r).mpr (Nat.ModEq.refl _)) (Nat.le_succ n))
  refine ⟨r+2^(n*reloj w d),fun i=>?_⟩
  obtain ⟨u,v⟩ := rompe (l.trans_le (cotas p d).1) n r i
  exact ⟨(g _).mpr (u.trans t),fun e=>v ((f _).mp e)⟩

theorem cambia (p : viajero w) (l : 0<d) (a : Vueltas w d 0) (n : ℕ) :
    ∃ x, viajero x ∧ ∀ t, let y := x+escala w*2^((n+1)*reloj w d+1)*t
      viajero y ∧ Trazo w y d ∧ Justas y d n := by
  obtain ⟨b,h⟩ := elige p l a n
  refine ⟨copia w d b,viaja p _ _,fun t=>?_⟩
  dsimp only
  have r : copia w d b+escala w*2^((n+1)*reloj w d+1)*t =
      copia w d (b+2^(n*reloj w d+1)*t) := by
    unfold copia eleva
    rw [Nat.succ_mul,add_comm (n*reloj w d),add_assoc (reloj w d),pow_add _ (reloj w d)]
    ring
  rw [r]
  exact ⟨viaja p _ _,(realiza p d _).1,h t⟩

end CodexBCuantasVueltas
#print axioms CodexBCuantasVueltas.clase
#print axioms CodexBCuantasVueltas.rompe
#print axioms CodexBCuantasVueltas.elige
#print axioms CodexBCuantasVueltas.cambia
