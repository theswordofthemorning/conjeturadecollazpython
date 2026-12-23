import CodexBFilasDescenso

/- Codex B · A igual número de pasos e impares se localiza un bloque
   añadiendo un tramo final de mitades. Todas las cotas son enteras. -/
namespace CodexBPosicion
open Salidas Reinicios CodexBTrazo CodexBTamanoSocio CodexBFilasDescenso
variable {d w x y D p a z : ℕ}

theorem exceso (d x : ℕ) :
    2^d*(iterar d x+1) ≤ 3^peso d x*(x+2^(d-peso d x)) := by
  induction d generalizing x with
  | zero => simp [iterar,peso]
  | succ d ih =>
    let v := peso d (T x)
    have b : v≤d := CodexBTrazo.cota d (T x)
    have k : 2*(3^v*(T x+2^(d-v))) ≥ 2*(2^d*(iterar d (T x)+1)) :=
      Nat.mul_le_mul_left _ (ih (T x))
    rw [iterar,peso,pow_succ',mul_assoc]
    apply k.trans
    change _ ≤ 3^(x%2+v)*(x+2^(d+1-(x%2+v)))
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · have e : 2*T x=x := by unfold T;split <;> omega
      rw [h,zero_add,show d+1-v=d-v+1 by omega,pow_succ' 2,mul_left_comm,
        mul_add,e]
    · have e : 2*T x=3*x+1 := by unfold T;split <;> omega
      have l : 0<2^(d-v) := by positivity
      rw [h,add_comm 1 v,pow_succ,show d+1-(v+1)=d-v by omega,mul_left_comm,
        mul_add,e,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)

def Sitio (D w p x y : ℕ) : Prop :=
  Cae D w p x y ∧ 2^p*(2^D*y) < 2^p*(3^w*x)+2^D

theorem alinea (h : Trazo d w x (2^(w+p)*y)) (t : 2*w+p<d) (l : 0<y) :
    Sitio (d+(w+p)) w p x y := by
  have g : Trazo (d+(w+p)) w x y :=
    junta h ((nulo (w+p)).mpr rfl)
  refine ⟨cae l g (by omega),?_⟩
  have e := exceso d x
  rw [h.1,h.2,mul_add,mul_one,mul_add] at e
  have k : 3^w*2^(d-w) ≤ 2^d*2^w := calc
    _ ≤ (2*2)^w * 2^(d-w) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) w)
    _ = 2^d*2^w := by
      rw [mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le (show w≤d by omega),mul_comm]
  have z := Nat.mul_lt_mul_of_pos_left
    (show 2^d*(2^(w+p)*y)<3^w*x+2^d*2^w by
      have : 0<2^d := by positivity
      omega)
    (by positivity : 0<2^p)
  rw [pow_add]
  convert z using 1 <;> ring

theorem orden (g : Sitio D w p x y) (h : Sitio D w p a z) (l : y<z) : x<a := by
  have s := (limites g.1.1).1
  have k : 2^p*(3^w*x)+2^D ≤ 2^p*(2^D*z) := calc
    _ ≤ 2^p*(2^D*y)+2^p*2^D := Nat.add_le_add (Nat.mul_le_mul_left _ s)
        (Nat.le_mul_of_pos_left _ (by positivity))
    _ = 2^p*(2^D*(y+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l)
  by_contra! m
  have u := Nat.mul_le_mul_left (2^p) (Nat.mul_le_mul_left (3^w) m)
  have := h.2
  omega

theorem unidad (h : Trazo d w x y) (a : 0<w) : y%3≠0 := by
  intro l
  have u := (CodexBFaseTrece.tres x d).mp (h.1.symm ▸ l)
  obtain ⟨k,e⟩ := u
  have g : Trazo d 0 x (3*k) := (nulo d).mpr (by rw [e];ring)
  have := g.2.symm.trans h.2
  omega

end CodexBPosicion
#print axioms CodexBPosicion.exceso
#print axioms CodexBPosicion.alinea
#print axioms CodexBPosicion.orden
#print axioms CodexBPosicion.unidad
