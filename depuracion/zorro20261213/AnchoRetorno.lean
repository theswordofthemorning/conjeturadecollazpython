/- Una franja menor para elegir fechas. El recuento conserva la franja
   original. Ocho paridades menos bastan incluso en la fase alta. -/
import MargenCortes
namespace Franjas.Enlace
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral Cuenta Estrecha
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 140000

def Interior (j p : Nat) := 2^j ≤ 3^p ∧ 22160*3^p < 22161*2^j

theorem siguiente {j p d a : Nat} (m : Interior j p)
    (menos : 3^a < 2^d) (mas : 2^(d+1054) < 3^(a+665)) :
    Interior (j+d) (p+a) ∨ Interior (j+(d+1054)) (p+(a+665)) := by
  have cociente : 22160*3^665 < 22161*2^1054 := by decide +kernel
  by_cases h : 2^(j+d) ≤ 3^(p+a)
  · left
    refine ⟨h,?_⟩
    rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt m.2))
      (Nat.mul_lt_mul_of_pos_left menos (by have := Nat.two_pow_pos j; omega))
  · right
    constructor
    · rw [Nat.pow_add 2 j,Nat.pow_add 3 p]
      exact Nat.le_trans (Nat.mul_le_mul_right _ m.1)
        (Nat.mul_le_mul_left _ (Nat.le_of_lt mas))
    · rw [← Nat.add_assoc,← Nat.add_assoc,Nat.pow_add 2 (j+d),Nat.pow_add 3 (p+a)]
      have l := Nat.mul_le_mul_right (22160*3^665) (Nat.le_of_not_ge h)
      have r := Nat.mul_lt_mul_of_pos_left cociente (Nat.two_pow_pos (j+d))
      rw [Nat.mul_left_comm, Nat.mul_left_comm (2^(j+d))] at l
      rw [Nat.mul_left_comm, Nat.mul_left_comm (2^(j+d)) 22161] at r
      exact Nat.lt_of_le_of_lt l r

theorem saltar {j p : Nat} (m : Interior j p) :
    Interior (j+24727) (p+15601) ∨ Interior (j+25781) (p+16266) :=
  siguiente (d:=24727) (a:=15601) m (by decide +kernel) (by decide +kernel)

theorem bajar {j p : Nat} (m : Interior j p)
    (h : 2^(j+24727) ≤ 3^(p+15601)) : Interior (j+24727) (p+15601) := by
  refine ⟨h,?_⟩
  rw [Nat.pow_add 3 p,Nat.pow_add 2 j,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt m.2))
    (Nat.mul_lt_mul_of_pos_left (by decide +kernel : 3^15601 < 2^24727)
      (by have := Nat.two_pow_pos j; omega))

theorem estrechar (n : Nat) : Interior (muestra n).1 (muestra n).2 := by
  induction n with
  | zero => unfold Interior; decide +kernel
  | succ n ih =>
    rw [muestra,proxima]
    split
    · exact bajar ih (by assumption)
    · exact (saltar ih).resolve_left fun x => by have := x.1; contradiction

theorem incluida {j p : Nat} (m : Interior j p) : Estrecha.Dentro j p := by
  unfold Interior at m
  unfold Estrecha.Dentro
  omega

def escala := 22160*2^21

def En (r b x : Nat) := (22160*b)*r≤escala*x ∧
    29999999*(escala*x)<30000000*((22161*b)*r)

def Marca (n j b : Nat) :=
  22160*b*2^j ≤ escala*3^peso j n ∧ escala*3^peso j n < 22161*b*2^j

theorem marcar {n j p : Nat} (m : Interior j p)
    (b : 999999*2^(21+j)<1000000*3^peso (21+j) n)
    (t : 2*3^peso (21+j) n<17*2^(21+j)) :
    Marca n (21+j) (3^14) ∨ Marca n (21+j) (3^15) := by
  have s := dosFranjas (incluida m) b t
  unfold Interior at m
  rcases s with ⟨h,_⟩|⟨h,_⟩
  · left
    unfold Marca escala
    rw [h,Nat.pow_add 3 14,Nat.pow_add 2 21]
    simp only [←Nat.mul_assoc]
    omega
  right
  unfold Marca escala
  rw [h,Nat.pow_add 3 15,Nat.pow_add 2 21]
  simp only [←Nat.mul_assoc]
  omega

theorem ubicar {r j b : Nat} (p : 0<r) (s : ∀ k≤j, r≤iterar k r)
    (e : 10000000*j≤r) (u : 22160*b*2^j≤escala*3^peso j r) (v : escala*3^peso j r<22161*b*2^j) :
    En r b (iterar j r) := by
  let A := 3^peso j r
  let B := 2^j
  let x := iterar j r
  have m : A*r≤B*x := pendiente r j
  have z : 29999999*r≤10000000*(3*r-j) := by omega
  have t := Nat.le_trans (Nat.mul_le_mul_right (B*x) z) (by
    rw [Nat.mul_assoc 10000000]
    exact Nat.mul_le_mul_left 10000000 (costo s))
  have w : 29999999*(B*x)≤30000000*(A*r) := by
    apply Nat.le_of_mul_le_mul_left _ p
    calc
      _ = (29999999*r)*(B*x) := by ac_rfl
      _ ≤ 10000000*(3*r*(A*r)) := t
      _ = _ := by rw [←Nat.mul_assoc 10000000,←Nat.mul_assoc 10000000 3]; change 30000000*r*(A*r)=_; ac_rfl
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
    calc
      _ = 22160*b*B*r := by unfold B; ac_rfl
      _ ≤ escala*A*r := Nat.mul_le_mul_right r u
      _ = escala*(A*r) := by ac_rfl
      _ ≤ escala*(B*x) := Nat.mul_le_mul_left _ m
      _ = _ := by unfold B x; ac_rfl
  apply (Nat.mul_lt_mul_left (Nat.two_pow_pos j)).mp
  calc
    _ = escala*(29999999*(B*x)) := by unfold B x; ac_rfl
    _ ≤ escala*(30000000*(A*r)) := Nat.mul_le_mul_left _ w
    _ = 30000000*(escala*A*r) := by ac_rfl
    _ < 30000000*((22161*b)*B*r) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right v p) (by decide)
    _ = _ := by unfold B; ac_rfl

theorem distancia {r b x y l : Nat} (t : r≤1024*2^(l+8)) (u : b=3^14 ∨ b=3^15)
    (a : En r b x) (d : En r b y) : x-y < 81*2^l := by
  have v := Nat.two_pow_pos l
  rw [Nat.pow_add] at t
  unfold En escala at a d
  rcases u with h|h <;> rw [h] at a d <;> omega

theorem reconocer {r b x y L : Nat} (t : r≤1024*2^(L+8)) (u : b=3^14 ∨ b=3^15)
    (a : En r b x) (d : En r b y)
    (e : x%81=y%81) (c : Coincide L x y) : x=y := by
  have z := identidad c
  have s : Nat.Coprime (2^L) (3^peso L y) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  have h : Nat.Coprime 81 (2^L) := Nat.Coprime.pow_right _ (by decide)
  have f : 2^L ∣ 3^peso L y*(x-y) :=
    ⟨iterar L x-iterar L y,by rw [Nat.mul_sub,Nat.mul_sub]; omega⟩
  have g : 2^L ∣ 3^peso L y*(y-x) :=
    ⟨iterar L y-iterar L x,by rw [Nat.mul_sub,Nat.mul_sub]; omega⟩
  have j := h.mul_dvd_of_dvd_of_dvd (by omega : 81 ∣ x-y) (s.dvd_of_dvd_mul_left f)
  have k := h.mul_dvd_of_dvd_of_dvd (by omega : 81 ∣ y-x) (s.dvd_of_dvd_mul_left g)
  rcases Nat.lt_trichotomy x y with v|v|v
  · exact (Nat.not_le_of_gt (distancia t u d a) (Nat.le_of_dvd (by omega) k)).elim
  · exact v
  exact (Nat.not_le_of_gt (distancia t u a d) (Nat.le_of_dvd (by omega) j)).elim

#print axioms estrechar
#print axioms incluida
#print axioms marcar
#print axioms ubicar
#print axioms distancia
#print axioms reconocer
end Franjas.Enlace
