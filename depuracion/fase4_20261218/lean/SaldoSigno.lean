import CuentaAlta

/-!
  El saldo cuenta sobre todo el parámetro, antes de imponer el signo.
  Su denominador es 928=32·29. En resto dos aún falta decidir el signo.
-/
namespace TablaAlta
variable {a b s k : ℕ} {r : Bool}

def cargaSigno (a s : ℕ) := if s=0 then a else 3*a

def pendiente (g b : ℕ) :=
  8*valor g (4*b) true + 4*valor (3*g) (8*b) true +
  2*valor (9*g) (16*b) true + valor (27*g) (32*b) true + 5

def saldo (a b s : ℕ) (r : Bool) :=
  let g := cargaSigno a s
  if r then pendiente g b else 16*valor g (2*b) true

def valida (a b s : ℕ) (r : Bool) : Prop :=
  s≤1 ∧ 0<b ∧ (if r then 8 else 4)*b ≤ cargaSigno a s

theorem normal (h : valida a b s r) : b<a := by
  cases r <;> simp only [valida,cargaSigno,Bool.false_eq_true,ite_false,ite_true] at h <;>
    split at h <;> omega

theorem hijos (h : valida a b s true) :
    valida a (2*b) s false ∧ valida (3*a) (2*b) s true := by
  simp only [valida,cargaSigno,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  split_ifs at * <;> omega

theorem superior (a b s : ℕ) (r : Bool) : saldo a b s r ≤ 928 := by
  have v (a b : ℕ) : valor a b true≤29 := (limites a b true).1
  let g := cargaSigno a s
  have h0 := v g (2*b)
  have h1 := v g (4*b)
  have h2 := v (3*g) (8*b)
  have h3 := v (9*g) (16*b)
  have h4 := v (27*g) (32*b)
  unfold g at h0 h1 h2 h3 h4
  cases r <;> simp only [saldo,pendiente,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem alto {a b : ℕ} (h : 8*b≤a) : valor a b true=5 := by
  simp only [valor,ite_true,par]
  split_ifs <;> omega

theorem dosHijos (h : valida a b s true) :
    2*saldo a b s true=saldo a (2*b) s false+saldo (3*a) (2*b) s true := by
  have p : cargaSigno (3*a) s=3*cargaSigno a s := by
    unfold cargaSigno
    split <;> ring
  have alto4 : valor (81*cargaSigno a s) (64*b) true=5 := by
    apply alto
    simp only [valida,ite_true] at h
    omega
  simp only [saldo,pendiente,ite_true,Bool.false_eq_true,ite_false,p]
  simp only [← mul_assoc (2:ℕ) 2,← mul_assoc (4:ℕ) 2,← mul_assoc (8:ℕ) 2,← mul_assoc (16:ℕ) 2,
    ← mul_assoc (32:ℕ) 2,← mul_assoc (3:ℕ) 3,← mul_assoc (9:ℕ) 3,← mul_assoc (27:ℕ) 3]
  norm_num only at *
  rw [alto4]
  omega

def elegidas : ℕ → ℕ → ℕ → ℕ → Bool → ℕ
  | 0,_,_,_,_ => 0
  | k+1,a,b,s,false => visitas k (cargaSigno a s) (2*b) true
  | k+1,a,b,s,true => elegidas k a (2*b) s false+elegidas k (3*a) (2*b) s true

theorem cuentaSigno (k : ℕ) (h : valida a b s r) :
    saldo a b s r*2^k ≤ 928*(elegidas k a b s r+altas k a b) := by
  induction k generalizing a b r with
  | zero =>
    rw [altas,ite_eq_right (by have := normal h;omega),elegidas,pow_zero,mul_one]
    exact superior a b s r
  | succ k ih =>
    rw [altas,ite_eq_right (by have := normal h;omega)]
    cases r with
    | false =>
      have hp := carga k (cargaSigno a s) (2*b) (by have := h.2.1;omega) true
      have hu : altas k (cargaSigno a s) (2*b)≤altas k a (2*b)+altas k (3*a) (2*b) := by
        unfold cargaSigno
        split <;> omega
      rw [elegidas,show saldo a b s false=16*valor (cargaSigno a s) (2*b) true by rfl,
          pow_succ]
      rw [show 16*valor (cargaSigno a s) (2*b) true*(2^k*2)=
        32*(valor (cargaSigno a s) (2*b) true*2^k) by ring]
      omega
    | true =>
      obtain ⟨h0,h1⟩ := hijos h
      have g := ih h0
      have p := ih h1
      rw [elegidas,pow_succ,mul_comm (2^k),←mul_assoc,mul_comm (saldo a b s true) 2,
        dosHijos h,add_mul]
      omega

#print axioms dosHijos
#print axioms cuentaSigno
end TablaAlta
