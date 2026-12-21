import BandaPar

/- Se retira un múltiplo de la pendiente siempre que la reserva ternaria
   alcance. El visitante es cualquier entero, elegido después del origen. -/
namespace RelojPar
open Salidas Reinicios
variable {n v u z h B y a W c : ℕ}

theorem resta (hu : 0 < u) (b : banda h (u+3^(W+B)*v) (iterar n y))
    (e : 3^peso n y*c = 3^(W+B+h)*v) :
    ∃ z, 0 < z ∧ y=z+2^n*c ∧ peso n y=peso n z ∧ banda h u (iterar n z) := by
  have k : 3^h*((u+3^(W+B)*v)+1) = 3^h*(u+1) + 3^peso n y*c := by
    rw [e,pow_add (3:ℕ) (W+B) h]
    ring
  unfold banda at b
  rw [k] at b
  have q : 2^h < 3^h*(u+1) := lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2 ≤ 3) h)
    (by
      rw [mul_add,mul_one]
      have : 0 < 3^h*u := by positivity
      omega)
  have g : 2^n*c ≤ y := by
    by_contra! l
    have f := ImparesSocio.compacto l
    omega
  obtain ⟨r,d⟩ := Nat.exists_eq_add_of_le g
  rw [add_comm] at d
  have l : peso n y=peso n r := by rw [d,(alzar _ _ _).2]
  have p : iterar n y=iterar n r+3^peso n y*c := by rw [d,(alzar _ _ _).1,(alzar _ _ _).2]
  rw [p] at b
  refine ⟨r,?_,d,l,by unfold banda; omega⟩
  by_contra! t
  have j : r=0 := by omega
  have f (i : ℕ) : iterar i 0=0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  rw [j,f] at b
  omega

theorem compara (e : 3^peso n y*c = 3^(W+B+h)*v)
    (m : 2^n*c < 2^16*(3^B*v)) : 2^n*3^(W+h) < 2^16*3^peso n y := by
  apply Nat.lt_of_mul_lt_mul_right (a:=3^B*v)
  calc
    _ = 2^n*(3^(W+B+h)*v) := by simp only [pow_add]; ring
    _ = 3^peso n y*(2^n*c) := by rw [←e]; ring
    _ < 3^peso n y*(2^16*(3^B*v)) := by gcongr
    _ = _ := by ring

theorem forzado (hu : 0 < u) (p : cierre a u W) (m : y < a+2^16*(3^B*v))
    (b : banda h (u+3^(W+B)*v) (iterar n y)) :
    W+B+h < peso n y := by
  by_contra! l
  obtain ⟨c,e⟩ := dvd_trans (pow_dvd_pow 3 l) (dvd_mul_right (3^(W+B+h)) v)
  have e' := e.symm
  obtain ⟨r,hr,d,f,g⟩ := resta hu b e'
  obtain ⟨ar,j⟩ := p r n h hr g
  have t := compara e' (by omega)
  rw [f] at t
  exact t.not_ge (j (mira g t))

#print axioms resta
#print axioms forzado
end RelojPar
