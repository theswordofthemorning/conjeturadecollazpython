/- Distribución del presupuesto de tiempos entre las componentes elegidas. -/
import PlazoTecho
namespace EscalaPlazo
open EscalasExcursion PlazoTecho OrigenExcursion ExcursionFinita PalabrasExcursion

def D (k : Nat) := 256*(3^51)^k
def H (k : Nat) := 4*(2^100)^k/(3^25)^k+1
def J (k : Nat) := H k+100*k
variable {k : Nat}

theorem margen (g : 2048≤k) : N (k+1)^16<D k^25 := by
  rw [TodoTecho.siguiente]
  unfold D
  exact TodoTecho.larga (c:=16) g (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem producto (k : Nat) : 3*M k+2<D k*H k := by
  have u : 0<(3^25)^k := Nat.pow_pos (by decide)
  have y : 4*(2^100)^k < H k*(3^25)^k :=
    (Nat.div_lt_iff_lt_mul u).mp (Nat.lt_succ_self _)
  have v := Nat.mul_lt_mul_of_pos_right y (Nat.pow_pos (n:=k) (by decide : 0<3^26))
  have e : H k*(3^25)^k*(3^26)^k=H k*(3^51)^k := by
    rw [Nat.mul_assoc,← Nat.mul_pow,← Nat.pow_add]
  rw [e,Nat.mul_assoc 4,Nat.mul_comm ((2^100)^k),← Nat.mul_pow] at v
  unfold M D
  rw [Nat.mul_assoc 256,Nat.mul_comm ((3^51)^k)]
  omega

theorem escaso (k : Nat) : (100*k+1)*(3^25)^k≤(2^100)^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ (2^100),Nat.mul_left_comm]
    calc
      _ ≤ (3^25)^k*((100*k+1)*2^100) := Nat.mul_le_mul_left _ (by omega)
      _ = (100*k+1)*(3^25)^k*2^100 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem tiempo (k : Nat) : J k^25≤N k^12 := by
  have g := Nat.div_mul_le_self (4*(2^100)^k) ((3^25)^k)
  have u : J k*(3^25)^k≤5*(2^100)^k := by
    unfold J H
    rw [Nat.add_assoc,Nat.add_mul,Nat.add_comm 1 (100*k)]
    have := escaso k
    omega
  have h : (5*(2^100)^k)^25≤N k^12*((3^25)^k)^25 := by
    unfold N
    rw [Nat.mul_pow,Nat.mul_pow 192]
    rw [Nat.mul_assoc (192^12),← Nat.pow_mul (2^126),Nat.mul_comm k 12,Nat.pow_mul (2^126) 12,
        ← Nat.pow_mul (2^100),Nat.mul_comm k 25,Nat.pow_mul (2^100) 25,
        ← Nat.pow_mul (3^25),Nat.mul_comm k 25,Nat.pow_mul (3^25) 25,← Nat.mul_pow _ _ k]
    exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide +kernel) _)
  have a := Nat.le_trans (Nat.pow_le_pow_left u 25) h
  rw [Nat.mul_pow] at a
  exact Nat.le_of_mul_le_mul_right a (Nat.pow_pos (Nat.pow_pos (by decide)))

theorem familia (g : 100≤k) : Muchos (D k) (Rapida (M k) (N k) (J k)) := by
  have h := cantidad g
  have d : D k+D k≤B k := by unfold D B; omega
  have u : D k+D k+cota (13*k) (25*k)≤BinomioExcursion.elegir (100*k) (25*k) := by
    rw [cotaB]; omega
  have p := promesas (k:=13*k) (w:=25*k) (l:=100*k) u
  rw [altoM,limiteN] at p
  exact plazo p (producto k)

end EscalaPlazo
#print axioms EscalaPlazo.margen
#print axioms EscalaPlazo.producto
#print axioms EscalaPlazo.tiempo
#print axioms EscalaPlazo.familia
