/- Escalas enteras. Los tres márgenes se comparan elevando a
   potencias enteras, sin logaritmos ni redondeo numérico. -/
import MasaExcursion
import ExcursionFinita
namespace EscalasExcursion
open BinomioExcursion MasaExcursion OrigenExcursion ExcursionFinita PalabrasExcursion

def N (k : Nat) := 192*(2^126)^k
def M (k : Nat) := 216*(3^26*2^100)^k
def B (k : Nat) := 513*(3^51)^k

theorem limiteN (k : Nat) : limite (13*k) (100*k)=N k := by
  unfold limite r N
  rw [show 2*(13*k)+3=3+26*k by omega,Nat.pow_add,← Nat.mul_assoc,
      Nat.mul_assoc _ (2^(26*k)),← Nat.pow_add,show 26*k+100*k=126*k by omega,Nat.pow_mul]

theorem altoM (k : Nat) : alto (13*k) (100*k)=M k := by
  unfold alto r M
  rw [show 2*(13*k)+3=3+26*k by omega,Nat.pow_add,← Nat.mul_assoc,
      Nat.mul_assoc _ (3^(26*k)),Nat.pow_mul 3,Nat.pow_mul 2,← Nat.mul_pow]

theorem cotaB (k : Nat) : cota (13*k) (25*k)=B k := by
  unfold cota r B
  rw [show 2*(13*k)+3+25*k=3+51*k by omega,Nat.pow_add,← Nat.mul_assoc,Nat.pow_mul]

theorem paso {u v x y a b : Nat} (h : u*x≤y) (c : 5*v≤6*u) (d : 6*a≤5*b) :
    v*(x*a)≤y*b := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<5)
  calc
    _ = (5*v)*(x*a) := by ac_rfl
    _ ≤ (6*u)*(x*a) := Nat.mul_le_mul_right _ c
    _ = (u*x)*(6*a) := by ac_rfl
    _ ≤ y*(5*b) := Nat.mul_le_mul h d
    _ = _ := by ac_rfl

theorem margen {k : Nat} (g : 100≤k) :
    ((100*k+1)*1026)*(3^126)^k≤(4^100)^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [← Nat.add_assoc,Nat.pow_succ,Nat.pow_succ (4^100)]
    exact paso (ih (by omega)) (by omega) (by decide +kernel)

theorem cantidad {k : Nat} (g : 100≤k) :
    B k+B k≤elegir (100*k) (25*k) := by
  have z := Nat.le_trans (margen g) (show (4^100)^k≤
    (100*k+1)*(elegir (100*k) (25*k)*3^(75*k)) by
      rw [← Nat.pow_mul,show 75*k=100*k-25*k by omega]
      exact inferior (by omega))
  have e : ((100*k+1)*1026)*(3^126)^k =
      (100*k+1)*((B k+B k)*3^(75*k)) := by
    unfold B
    rw [← Nat.pow_mul,← Nat.pow_mul 3 51,← Nat.add_mul,
        Nat.mul_assoc 1026,← Nat.pow_add,show 51*k+75*k=126*k by omega]
    rw [Nat.mul_assoc (100*k+1)]
  rw [e] at z
  have w := Nat.le_of_mul_le_mul_left z (by omega)
  rw [Nat.mul_comm _ (3^(75*k)),Nat.mul_comm (elegir _ _) (3^(75*k))] at w
  exact Nat.le_of_mul_le_mul_left w (Nat.pow_pos (by decide))

theorem potencias {a b x y i j k : Nat} (g : 100≤k)
    (u : (a*x^100)^i<(b*y^100)^j) (v : x^i≤y^j) :
    (a*x^k)^i<(b*y^k)^j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.pow_add,Nat.pow_add y,← Nat.mul_assoc,← Nat.mul_assoc b,
      Nat.mul_pow (a*x^100),Nat.mul_pow (b*y^100),
      ← Nat.pow_mul x m,Nat.mul_comm m i,Nat.pow_mul x i,
      ← Nat.pow_mul y m,Nat.mul_comm m j,Nat.pow_mul y j]
  have w : 0<y^j := by
    by_cases z : y^j=0
    · rw [Nat.mul_pow b,← Nat.pow_mul y,Nat.mul_comm 100 j,Nat.pow_mul y,z] at u
      simp at u
    omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _))
    (Nat.mul_lt_mul_of_pos_right u (Nat.pow_pos w))

theorem pico {k : Nat} (g : 100≤k) : N k^28<M k^25 :=
  potencias g (by decide +kernel) (by decide +kernel)

theorem numero {k : Nat} (g : 100≤k) : N k^16<B k^25 :=
  potencias g (by decide +kernel) (by decide +kernel)

theorem finitas {k : Nat} (g : 100≤k) :
    N k^28<M k^25 ∧ N k^16<B k^25 ∧
    Muchos (B k) (fun m => B k≤m ∧ BajaTras (M k) (N k) m) := by
  have h := cantidad g
  rw [← cotaB k] at h
  have y := suficientes (k:=13*k) (l:=100*k) (w:=25*k) h
  rw [cotaB,altoM,limiteN] at y
  exact ⟨pico g,numero g,y⟩

end EscalasExcursion
#print axioms EscalasExcursion.cantidad
#print axioms EscalasExcursion.pico
#print axioms EscalasExcursion.numero
#print axioms EscalasExcursion.finitas
