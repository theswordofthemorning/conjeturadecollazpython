import CodexBCuentaPalabras

/- Codex B · Una cota de cola sin constantes reales ni redondeos.
   A indica la escala de entrada, r el descuento de la altura exigida. -/
namespace CodexBColaEntera
open Salidas Reinicios Cota Finset CodexBCuentaPalabras
variable {x D A j k n r t v : ℕ}

def altos (D A j r : ℕ) :=
  (range (2^(A+D))).filter (fun z=>2^D≤2^r*iterar j z)

theorem mem : x ∈ altos D A j r ↔ x<2^(A+D) ∧ 2^D≤2^r*iterar j x := by
  simp [altos]

theorem precio (g : x ∈ altos D A j r) (h : j≤A+D) :
    2^j≤2^(A+r+1)*3^(peso j x) := by
  obtain ⟨l,q⟩ := mem.mp g
  have u := Nat.pow_le_pow_right (by decide : 0<2)
    (show j-peso j x≤A+D by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^D by positivity)
  calc
    _ ≤ 2^j*(2^r*iterar j x) := Nat.mul_le_mul_left _ q
    _ ≤ 2^r*(2^j*(iterar j x+1)) := by rw [mul_left_comm];gcongr;omega
    _ ≤ 2^r*(3^peso j x*(x+2^(j-peso j x))) :=
      Nat.mul_le_mul_left _ (RelojPar.altos j x)
    _ ≤ 2^r*(3^peso j x*(2*2^(A+D))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [pow_add,pow_succ,pow_add];ring

theorem por_sitio (g : x ∈ altos D A j r) (h : j≤A+D) :
    128^j ≤ 2^(A+r+1)*(valor j x*2^j)^2 := by
  calc
    _ = 2^j*16^j*(2^j)^2 := by
      rw [show (128:ℕ)=2*16*2^2 by decide,mul_pow,mul_pow,pow_right_comm (2:ℕ) 2]
    _ ≤ 2^(A+r+1)*3^peso j x*16^j*(2^j)^2 := by gcongr;exact precio g h
    _ = 2^(A+r+1)*((16^j*3^peso j x)*(2^j)^2) := by ring
    _ ≤ _ := by rw [mul_pow];gcongr;exact valor_alto x j

theorem cuadrados (h : j≤A+D) :
    (altos D A j r).card^2*128^j ≤ 2^(3*A+1+r)*(2^D)^2*121^j := by
  by_cases p : (altos D A j r).Nonempty
  · obtain ⟨x,g,l⟩ := exists_min_image _ (valor j) p
    let s := altos D A j r
    have u : s.card*valor j x ≤ ∑ y ∈ range (2^(A+D)), valor j y := by
      calc
        _ = ∑ _ ∈ s, valor j x := (sum_const_nat (fun _ _=>rfl)).symm
        _ ≤ ∑ y ∈ s, valor j y := sum_le_sum l
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
    have f := Nat.mul_le_mul_right (2^j) u
    rw [completa h] at f
    calc
      _ ≤ s.card^2*(2^(A+r+1)*(valor j x*2^j)^2) := Nat.mul_le_mul_left _ (por_sitio g h)
      _ = 2^(A+r+1)*(s.card*valor j x*2^j)^2 := by ring
      _ ≤ 2^(A+r+1)*(2^(A+D)*11^j)^2 := by gcongr
      _ = _ := by
        rw [show (121:ℕ)=11^2 by decide,pow_right_comm (11:ℕ),
          show 3*A+1+r=(A+r+1)+A+A by omega,pow_add _ (A+r+1+A),
          pow_add _ (A+r+1),pow_add _ A D]
        ring
  rw [not_nonempty_iff_eq_empty.mp p,card_empty]
  simp

theorem descuento (h : 13*t≤j) : 2^t*121^j≤128^j := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add,pow_mul,pow_mul,←mul_assoc,←mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide +kernel) _)
    (Nat.pow_le_pow_left (by decide) _)

/-- La forma que se usa en los tres recuentos siguientes. -/
theorem cola (h : j≤A+D) (q : 13*t≤j) (l : 3*A+1+r+2*k≤t+4) :
    (altos D A j r).card*2^k ≤ 4*2^D := by
  let n := (altos D A j r).card
  have a := cuadrados (r:=r) h
  change n^2*128^j ≤ _ at a
  have u := Nat.pow_le_pow_right (by decide : 0<2) l
  rw [pow_add,pow_add _ t,pow_mul,pow_right_comm (2:ℕ) 2] at u
  apply Nat.mul_self_le_mul_self_iff.mp
  rw [←pow_two,←pow_two]
  apply Nat.le_of_mul_le_mul_right _ (show 0<128^j by positivity)
  calc
    _ = n^2*128^j*(2^k)^2 := by unfold n;ring
    _ ≤ 2^(3*A+1+r)*(2^D)^2*121^j*(2^k)^2 := Nat.mul_le_mul_right _ a
    _ = (2^(3*A+1+r)*(2^k)^2)*(2^D)^2*121^j := by ring
    _ ≤ (2^t*2^4)*(2^D)^2*121^j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u)
    _ = (4*2^D)^2*(2^t*121^j) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (descuento q)

end CodexBColaEntera

#print axioms CodexBColaEntera.precio
#print axioms CodexBColaEntera.por_sitio
#print axioms CodexBColaEntera.cuadrados
#print axioms CodexBColaEntera.descuento
#print axioms CodexBColaEntera.cola
