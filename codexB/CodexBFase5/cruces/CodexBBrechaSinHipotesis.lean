import CodexBSeparacionLogaritmica
import CodexBOrdenTotalAfin

/- Codex B · La separación relativa que necesita R41 para todos
   los pesos. Se cierra su hipótesis Externa con dos aproximaciones
   simultáneas y la verificación finita ya incluida en el laboratorio. -/
namespace CodexBBrechaSinHipotesis
open Real
open CodexBBrechaRelativa (Externa Vale verificada general escala)
variable {a b : ℕ}
set_option maxHeartbeats 1500000

theorem minimo (g : 3^b<2^a) : 3*b<2*a := by
  by_contra! q
  have t := Nat.pow_le_pow_right (by decide : 0<2) q
  rw [mul_comm 2 a,pow_mul,pow_mul] at t
  have w := Nat.pow_le_pow_left (by decide : 2^3≤3^2) b
  have l := Nat.pow_lt_pow_left g (by decide : 2≠0)
  rw [←pow_mul,mul_comm b 2,pow_mul] at l
  exact l.not_ge (t.trans w)

theorem logaritmo (g : 3^b<2^a) :
    0<(a:ℝ)*log 2-b*log 3 ∧
      (a:ℝ)*log 2-b*log 3 ≤ (2^a-3^b)/3^b := by
  have s : (3:ℝ)^b<2^a := by exact_mod_cast g
  have v := log_lt_log (by positivity) s
  have p := Real.log_le_sub_one_of_pos (by positivity : 0<(2:ℝ)^a/3^b)
  rw [log_pow,log_pow] at v
  rw [log_div (by positivity) (by positivity),log_pow,log_pow,←div_self (by positivity :
    (3:ℝ)^b≠0),←sub_div] at p
  exact ⟨sub_pos.mpr v,p⟩

theorem grande (h : 4096≤b) (l : a<2*b) (g : 3^b<2^a) :
    2^a≤2^b*(2^a-3^b) := by
  obtain ⟨u,v⟩ := logaritmo g
  have r := (CodexBSeparacionLogaritmica.grande h (minimo g) l u).trans
    (mul_le_mul_of_nonneg_left v (by positivity))
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at r
  have E : 3^b≤2^(b-1)*(2^a-3^b) := by
    exact_mod_cast (by rw [Nat.cast_mul,Nat.cast_sub g.le];push_cast;exact r :
      ((3^b:ℕ):ℝ) ≤ ↑(2^(b-1)*(2^a-3^b):ℕ))
  have M : 2^a-3^b≤2^(b-1)*(2^a-3^b) := Nat.le_mul_of_pos_left _ (by positivity)
  rw [show (2:ℕ)^b=2*2^(b-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)],
    mul_assoc]
  omega

theorem externa : Externa := by
  intro a b z h l g
  by_cases w : b≤4096
  · have p := verificada w b h le_rfl a g
    rwa [escala,max_eq_right (by omega : 2≤b)] at p
  rcases lt_or_eq_of_le l with q|rfl
  · exact grande (by omega) q g
  have t : 2*3^b≤2^(2*b) := by
    have a : (2:ℕ)*3^3≤4^3 := by decide
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤b by omega)
    rw [pow_mul,pow_add,pow_add,←mul_assoc]
    exact Nat.mul_le_mul a (Nat.pow_le_pow_left (by decide) _)
  have W : 2≤2^b := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤b by omega)
  exact (show 2^(2*b)≤2*(2^(2*b)-3^b) by omega).trans (Nat.mul_le_mul_right _ W)

theorem todos (w : ℕ) : Vale w := general externa w

end CodexBBrechaSinHipotesis
#print axioms CodexBBrechaSinHipotesis.minimo
#print axioms CodexBBrechaSinHipotesis.grande
#print axioms CodexBBrechaSinHipotesis.externa
#print axioms CodexBBrechaSinHipotesis.todos
