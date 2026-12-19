import Referencia

/-! Conexión de cada palabra de referencia con su origen. -/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}
variable {C i d u z : ℕ} {U V F : ℕ → Prop}

theorem Marco.referencia (h : Marco n a j b w)
    (hr : r < cantidad (tipo a j b) w) (hi : 0 < i) :
    i ≤ compara (tipo a j b) w r i ∧ compara (tipo a j b) w r i ≤ 2^(4*n)*i := by
  let f := largo (tipo a j b)
  have hf : f≤2*n := Nat.mul_le_mul_left _ h.nivel
  let A := cantidad (tipo a j b) w
  have ha : 0<A := Nat.mul_pos (by positivity : 0<(2:ℕ)^f) h.impar.pos
  have hb : A ≤ 2^(3*n) :=
    (Nat.mul_le_mul_left (2^f) h.hw).trans (by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega))
  change r < A at hr
  change i ≤ A*i+r ∧ A*i+r ≤ _
  refine ⟨(Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_right ..),?_⟩
  have hv : r < A*i := hr.trans_le (Nat.le_mul_of_pos_right _ hi)
  refine (show A*i+r ≤ 2*(A*i) by omega).trans ?_
  rw [←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul_left 2 hb).trans ?_
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by have := h.h; omega)

def bien (k : ℕ) (p : Pt) (w r i : ℕ) := juntas k (w*i) p (base (largo p) r)

theorem Marco.alcanza (h : Marco n a j b w) (hr : r < cantidad (tipo a j b) w)
    (hi : 2^(C*plazo n m) ≤ i) (he : bien (letras n m) (tipo a j b) w r i) :
    Nexo C (compara (tipo a j b) w r i) (origen a j b w i) := by
  have hp : 0 < i := lt_of_lt_of_le (by positivity) hi
  obtain ⟨h1,h2⟩ := h.altura hp
  obtain ⟨h3,h4⟩ := h.referencia hr hp
  have hl : 2^(4*n) ≤ 2^plazo n m :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
  have hs : largo (tipo a j b)≤2*n := Nat.mul_le_mul_left _ h.nivel
  refine ⟨plazo n m,hi.trans h3,hi.trans h1,h4.trans (Nat.mul_le_mul hl h1),
    h2.trans (Nat.mul_le_mul hl h3),largo (tipo a j b)+letras n m,?_,j+letras n m,
    ?_,(cita he).symm⟩ <;> unfold plazo <;> have := h.hj <;> omega

def error (p q : Pt) (k y : ℕ) : ℝ :=
  if walk k y p = walk k y q then 0 else 1

theorem periodo (p q : Pt) (k n j : ℕ) : error p q k (2^k*n+j)=error p q k j := by
  simp only [error,TresPistas.periodo]

theorem bruto (hw : Odd w) (p q : Pt) (hn : 2^k≤N) :
    (∑ i ∈ range N, error p q k (w*i)) ≤ 2*N*survive k p q := by
  have he := congrFun (Parejas.gira_media (periodo p q) hw 0) k
  have ha : 0 ≤ survive k p q := survive_nonneg ..
  have hv : (∑ i ∈ range (2^k), error p q k (w*i)) = survive k p q*2^k := by
    simp only [media,Parejas.gira,Nat.zero_add] at he
    exact (div_eq_iff (by positivity : (2:ℝ)^k ≠ 0)).mp he
  let s := N/2^k+1
  have hu : N ≤ 2^k*s := (Nat.lt_mul_div_succ N (by positivity : 0<2^k)).le
  have hx : (s:ℝ)*2^k ≤ 2*N := by
    rw [mul_comm]
    have h : 2^k*s ≤ 2*N := by
      unfold s
      rw [Nat.mul_succ]
      have := Nat.mul_div_le N (2^k)
      omega
    exact_mod_cast h
  have hs (i j : ℕ) : error p q k (w*(2^k*i+j))=error p q k (w*j) := by
    rw [show w*(2^k*i+j)=2^k*(w*i)+w*j by ring,periodo]
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hu)
    (fun _ _ _ => (show 0≤error p q k _ by unfold error;split <;> norm_num))).trans ?_
  rw [acumular _ _ _ hs,hv,mul_comm (survive ..),←mul_assoc]
  exact mul_le_mul_of_nonneg_right hx ha

end
#print axioms Marco.referencia
#print axioms Marco.alcanza
#print axioms bruto
end Longitud
