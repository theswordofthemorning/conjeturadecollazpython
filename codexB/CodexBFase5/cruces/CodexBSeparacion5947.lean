import CodexBNudoCorto

/- Codex B · Separación entre potencias indicada para descartar
   un retorno breve. Para cada p se controla la primera potencia
   de dos mayor que 3^p y por monotonía todas las siguientes. -/
namespace CodexBSeparacion5947
variable {p e b n k : ℕ}

def tabla : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => true
  | k+1,b,x,m =>
    let y := 3*x
    let t := if 4*m≤y then 4*m else 2*m
    decide (t≤y ∧ 1769472*y<(1769472-(b+1))*(2*t)) && tabla k (b+1) y t

set_option maxRecDepth 42000 in
set_option maxHeartbeats 90000000 in
theorem cuenta : tabla 2300 0 1 1=true := by decide +kernel

theorem mantiene (h : 2^n≤3^b ∧ 1769472*3^b<(1769472-b)*(2*2^n))
    (g : 3^b<2^e) : 1769472*3^b<(1769472-b)*2^e := by
  have f := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (h.1.trans_lt g)
  have l := Nat.pow_le_pow_right (by decide : 0<2) (show n+1≤e by omega)
  rw [pow_succ'] at l
  exact h.2.trans_le (Nat.mul_le_mul_left _ l)

theorem correcta (g : tabla k b (3^b) (2^n)=true) :
    ∀ r, b<r → r≤b+k → ∀ i : ℕ, 3^r<2^i → 1769472*3^r<(1769472-r)*2^i := by
  induction k generalizing b n with
  | zero => intro r q t;omega
  | succ k ih =>
    rw [tabla] at g
    let m := if 4*2^n≤3*3^b then n+2 else n+1
    have f : (if 4*2^n≤3*3^b then 4*2^n else 2*2^n)=2^m := by
      unfold m
      split <;> rw [pow_add] <;> ring
    simp only [f,Bool.and_eq_true,decide_eq_true_eq] at g
    rw [←pow_succ' 3 b] at g
    intro r q t
    by_cases s : r=b+1
    · subst r
      exact fun _=>mantiene (n:=m) g.1
    exact ih (b:=b+1) (n:=m) g.2 r (by omega) (by omega)

theorem brecha (a : 0<p) (l : p+e≤5947) (h : 3^p<2^e) :
    1769472*3^p<(1769472-p)*2^e := by
  apply correcta (b:=0) (n:=0) (k:=2300) cuenta p a _ e h
  by_contra! v
  have g := Nat.pow_le_pow_right (by decide : 0<2) (by omega : e≤3646)
  have j := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2301≤p)
  exact (lt_of_le_of_lt j (h.trans_le g)).not_ge (by decide +kernel)

end CodexBSeparacion5947
#print axioms CodexBSeparacion5947.cuenta
#print axioms CodexBSeparacion5947.brecha
