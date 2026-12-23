import CodexBVentajaInicial

/- Codex B · Separación muy débil de potencias. La prueba hasta
   4096 no requiere cotas externas. Para quitar el límite se
   explicita en la hipótesis la consecuencia usada de Ellison. -/
namespace CodexBDistanciaPotencias

def Separa (w : ℕ) := ∀ b, 0<b → b≤w → ∀ a : ℕ, b<3*Nat.dist (2^a) (3^b)

def tramos : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_=>true
  | k+1,b,x,m=>
    let y := 3*x
    let n := if 4*m≤y then 4*m else 2*m
    decide (b+1<3*(y-n) ∧ b+1<3*(2*n-y)) && tramos k (b+1) y n

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem corta : tramos 4096 0 1 1=true := by decide +kernel

theorem par {b n : ℕ} (h : b<3*(3^b-2^n) ∧ b<3*(2*2^n-3^b)) (a : ℕ) :
    b<3*Nat.dist (2^a) (3^b) := by
  rcases le_or_gt a n with v|v
  · have e := Nat.pow_le_pow_right (by decide : 0<2) v
    rw [Nat.dist_eq_sub_of_le (by omega : 2^a≤3^b)]
    omega
  have e := Nat.pow_le_pow_right (by decide : 0<2) (by omega : n+1≤a)
  rw [pow_succ'] at e
  rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega : 3^b≤2^a)]
  omega

theorem correcta {k b n : ℕ} (g : tramos k b (3^b) (2^n)=true) :
    ∀ r, b<r → r≤b+k → ∀ a : ℕ, r<3*Nat.dist (2^a) (3^r) := by
  induction k generalizing b n with
  | zero => intro r p t;omega
  | succ k ih =>
    rw [tramos] at g
    let m := if 4*2^n≤3*3^b then n+2 else n+1
    have e : (if 4*2^n≤3*3^b then 4*2^n else 2*2^n)=2^m := by
      unfold m
      split <;> rw [pow_add] <;> ring
    simp only [e,Bool.and_eq_true,decide_eq_true_eq] at g
    rw [←pow_succ' 3 b] at g
    intro r p l
    by_cases s : r=b+1
    · subst r
      exact par (n:=m) g.1
    exact ih (b:=b+1) (n:=m) g.2 r (by omega) (by omega)

theorem verificada {w : ℕ} (l : w≤4096) : Separa w :=
  fun b p s=>correcta (k:=4096) (b:=0) (n:=0) corta b p (by omega)

def CotaExterna := ∀ a b : ℕ, 28≤a → 0<b → a≤Nat.dist (2^a) (3^b)

theorem general (h : CotaExterna) (w : ℕ) : Separa w := by
  intro b p _ a
  by_cases l : b≤4096
  · exact verificada l b p le_rfl a
  rcases le_or_gt b a with s|s
  · have t := h a b (by omega) p
    omega
  have e := Nat.pow_le_pow_right (by decide : 0<2) (by omega : a+1≤b)
  have v := Nat.pow_le_pow_left (by decide : 2≤3) b
  have z : b<2^b := Nat.lt_two_pow_self
  rw [pow_succ'] at e
  rw [Nat.dist_eq_sub_of_le (by omega : 2^a≤3^b)]
  omega

end CodexBDistanciaPotencias
#print axioms CodexBDistanciaPotencias.corta
#print axioms CodexBDistanciaPotencias.correcta
#print axioms CodexBDistanciaPotencias.verificada
#print axioms CodexBDistanciaPotencias.general
