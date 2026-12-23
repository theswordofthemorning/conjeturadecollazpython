import CodexBLaDistanciaDeLosTres
import CodexBLongitudDeUnaCopia

/- Codex B · R285. Para usar un umbral de altura común sólo
   se cobran las cifras distintas de 3. -/
namespace CodexBAlturaSegunLasCifras
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBCuatroCifrasYElExtremo (cifra)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBFinDeLosTres (baja)
open CodexBCuantasCifrasPuedenSubir (subidas marca cota)
open CodexBDosVentanasQueSeDesplazan (suma)
open CodexBLaDistanciaDeLosTres (Racha larga)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x h n d i k w : ℕ}
set_option maxHeartbeats 1600000

def Umbral (x h : ℕ) := 3^h*(x+1)≤4^h

theorem propaga (g : Umbral x h) (b : h≤k) : Umbral x k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le b
  unfold Umbral at *
  rw [pow_add,pow_add,mul_comm _ (3^r),mul_assoc,mul_comm _ (4^r)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) g

theorem bits (l : x<2^w) : Umbral x (3*w) := by
  unfold Umbral
  rw [pow_mul,pow_mul]
  refine (Nat.mul_le_mul_left _ (show x+1≤2^w by omega)).trans ?_
  rw [←mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem balance (p : Sitio x) (d : ℕ) :
    2^subidas x d*(U^[d] x+1) ≤ 3^subidas x d*(x+1) := by
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    unfold subidas at *
    rw [Function.iterate_succ_apply',suma,zero_add,show marca x d=
      (if cifra (U^[d] x)=3 then 0 else 1) from rfl]
    split
    · rename_i e
      have := baja (mantiene p d) e
      rw [add_zero]
      exact (Nat.mul_le_mul_left _ (by omega)).trans ih
    have g : 2*(U (U^[d] x)+1)≤3*(U^[d] x+1) := by
      have := CodexBCuatroPasosDeUve.maximo (mantiene p d)
      omega
    rw [pow_succ,pow_succ',mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left _ g).trans (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ ih)

theorem libre (p : Sitio x) (u : subidas x d≤w) :
    2^w*(U^[d] x+1) ≤ 3^w*(x+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [pow_add,pow_add,mul_comm _ (2^m),mul_comm _ (3^m),mul_assoc,mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (balance p _)

theorem cabe (p : Sitio x) (g : Umbral x h) (a : h≤k) (u : subidas x d≤k) :
    U^[d] x<2^k := by
  have t := propaga g a
  unfold Umbral at t
  rw [show 4=2*2 by decide,mul_pow] at t
  exact Nat.le_of_mul_le_mul_left ((libre p u).trans t) (by positivity : 0<2^k)

theorem primero (p : Sitio x) (g : Umbral x h) (a : h≤k) (u : i≤k) :
    U^[i] x<2^k :=
  cabe p g a ((cota x i).trans u)

theorem agrega (x i d : ℕ) : subidas x (i+d)=subidas x i+subidas (U^[i] x) d := by
  induction d with
  | zero => simp [subidas,suma]
  | succ d ih =>
    unfold subidas at *
    rw [←add_assoc,suma,ih,suma,zero_add,zero_add,add_assoc]
    unfold marca
    rw [←Function.iterate_add_apply,add_comm d i]

theorem corta (p : Sitio x) (g : Umbral x h) (b : 2*h≤k) (a : i≤h) :
    ∃ r, h≤r+1 ∧ r<k ∧ cifra (U^[r] (U^[i] x))≠3 := by
  have l : 0<h := by
    by_contra! l
    rw [show h=0 by omega] at g
    unfold Umbral at g
    norm_num at g
    unfold Sitio at p
    omega
  by_contra! e
  let z := U^[h-1] (U^[i] x)
  have v : Racha z (h+1) := by
    intro j t
    unfold z
    rw [←Function.iterate_add_apply]
    exact e _ (by omega) (by omega)
  have u := larga (mantiene (mantiene p i) (h-1)) v
  have m : z<2^(2*h) := by
    unfold z
    rw [←Function.iterate_add_apply]
    exact primero p g (by omega) (by omega)
  rw [show 2*(h+1)=2+2*h by omega,pow_add,show (2:ℕ)^2=4 by decide] at u
  omega

end CodexBAlturaSegunLasCifras
#print axioms CodexBAlturaSegunLasCifras.propaga
#print axioms CodexBAlturaSegunLasCifras.bits
#print axioms CodexBAlturaSegunLasCifras.balance
#print axioms CodexBAlturaSegunLasCifras.cabe
#print axioms CodexBAlturaSegunLasCifras.primero
#print axioms CodexBAlturaSegunLasCifras.agrega
#print axioms CodexBAlturaSegunLasCifras.corta

