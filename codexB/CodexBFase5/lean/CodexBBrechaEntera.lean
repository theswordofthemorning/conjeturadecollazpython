import CodexBEtiquetasV

/- Codex B · En dos llegadas a la misma altura se puede cancelar
   una potencia común de tres antes de cobrar el término aditivo.
   Para conservar el orden de los relojes ≤ H basta P ≥ 3^H. -/
namespace CodexBBrechaEntera
open Salidas Reinicios CodexBPrecioTecho
variable {x y i j u v H P : ℕ}

theorem margen (a : i≤H) (b : j≤H) (h : 0<H)
    (g : 2^j*3^u<2^i*3^v) :
    2^j*3^u*3^H + 3^i*3^v ≤ 2^i*3^v*3^H := by
  rcases le_or_gt v (u+(H-i)) with l|l
  · have w : 2^j*3^u*3^(H-i)+3^v≤2^i*3^v*3^(H-i) := by
      have d : 3^v ∣ 2^j*3^u*3^(H-i) := by
        rw [mul_assoc,←pow_add]
        exact dvd_mul_of_dvd_right (pow_dvd_pow 3 l) _
      have e : 3^v ∣ 2^i*3^v*3^(H-i) :=
        dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have q := Nat.mul_lt_mul_of_pos_right g (show 0<3^(H-i) by positivity)
      obtain ⟨m,r⟩ := d
      obtain ⟨n,s⟩ := e
      rw [r,s] at q ⊢
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left q)
    have q := Nat.mul_le_mul_right (3^i) w
    rw [add_mul,mul_assoc (2^j*3^u),mul_assoc (2^i*3^v),←pow_add,Nat.sub_add_cancel a] at q
    rwa [mul_comm (3^v) (3^i)] at q
  have t : 3*(2^j*3^u)≤2^i*3^v := by
    have w := Nat.pow_le_pow_right (show 0<2 by decide) b
    have e := Nat.pow_le_pow_left (show 2≤3 by decide) (H-i)
    have z : 2^j≤2^i*3^(H-i) := by
      apply w.trans
      refine le_trans ?_ (Nat.mul_le_mul_left _ e)
      rw [←pow_add,Nat.add_sub_of_le a]
    calc
      _ ≤ 3*(2^i*3^(H-i)*3^u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ z)
      _ = 2^i*3^(u+(H-i)+1) := by rw [pow_succ,pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)
  have d : 2*3^i≤2^i*3^H := by
    rcases Nat.eq_zero_or_pos i with rfl|p
    · rw [pow_zero,pow_zero,one_mul,mul_one]
      exact Nat.one_lt_pow h.ne' (by decide : 1<3)
    exact Nat.mul_le_mul (Nat.one_lt_pow p.ne' (by decide : 1<2))
      (Nat.pow_le_pow_right (by decide) a)
  linarith only [Nat.mul_le_mul_right (3^H) t,Nat.mul_le_mul_right (3^v) d,
    Nat.zero_le (3^i*3^v)]

theorem orden (h : 0<H) (q : 3^H≤P) (a : i≤H) (b : j≤H)
    (r : iterar i x=P) (s : iterar j y=P) (w : x≤y) :
    2^j*3^peso i x≥2^i*3^peso j y := by
  by_contra! f
  have d := margen a b h f
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le q
  have e : 2^j*3^peso i x*P+3^i*3^peso j y ≤ 2^i*3^peso j y*P := by
    rw [t,mul_add,mul_add]
    linarith only [d,Nat.mul_le_mul_right k f.le]
  have v := CodexBMaximo.techo i x
  rw [r,PrecioCamino.bruto] at v
  have l := BasesPadres.cota j y
  rw [s] at l
  linarith only [e,Nat.mul_le_mul_left (3^peso j y) v,
    Nat.mul_le_mul_left (3^peso i x) l,
    Nat.mul_le_mul_left (3^peso i x*3^peso j y) w,
    show 0<2^i*3^peso j y by positivity]

end CodexBBrechaEntera

#print axioms CodexBBrechaEntera.margen
#print axioms CodexBBrechaEntera.orden
