import Reinicios

/- Los parámetros se prolongan con múltiplos de 2^(j-16). La comprobación
   de los pares de la tabla es del núcleo. La exhaustividad del listado
   entre 2^32 candidatos se controla por dos programas externos. -/
namespace DescensosPiloto
open Salidas Reinicios
variable {j t x : Nat}

def P (t : Nat) := 212383+589824*t

theorem coeficiente (j x : Nat) : 3^peso j x*x ≤ 2^j*iterar j x := by
  induction j generalizing x with
  | zero => simp [peso,iterar]
  | succ j ih =>
    have a : 3^(x%2)*x ≤ 2*T x := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one x with h|h
      · simp only [h,Nat.pow_zero,Nat.one_mul,ite_true]; omega
      · simp only [h,Nat.pow_one,Nat.one_ne_zero,ite_false]; omega
    rw [peso,iterar,Nat.pow_add,Nat.mul_comm _ (3^peso j (T x)),Nat.mul_assoc,
      Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ a) (by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left 2 (ih _))

theorem extender (hj : 16 ≤ j) (ha : iterar j (P t) < P t) (q : Nat) :
    iterar j (P (t + 2^(j-16)*q)) < P (t + 2^(j-16)*q) := by
  have c : 3^peso j (P t) ≤ 2^j := by
    have e := Nat.le_trans (coeficiente j (P t)) (Nat.mul_le_mul_left _ (Nat.le_of_lt ha))
    exact Nat.le_of_mul_le_mul_right e (by unfold P; omega)
  have e : P (t + 2^(j-16)*q) = P t+2^j*(9*q) := by
    unfold P
    have a : 589824*2^(j-16) = 2^j*9 := by
      rw [show 589824 = 9*2^16 by decide,Nat.mul_assoc,←Nat.pow_add,
        Nat.add_sub_of_le hj,Nat.mul_comm]
    rw [Nat.mul_add,Nat.add_assoc,←Nat.mul_assoc 589824,a,Nat.mul_assoc]
  rw [e,(alzar _ _ _).1]
  exact Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_right _ c)

def datos : List (Nat × Nat) :=
  [(98293300,411), (166447710,463), (208263020,468), (214899518,421),
   (270038342,417), (277230142,403), (339195907,430), (372748958,413),
   (503579454,390), (698702802,401), (759288012,441), (801493763,390),
   (835360786,428), (925491026,394), (1005825182,436), (1059592094,411),
   (1129303915,395), (1286120786,392), (1381240542,447), (1478243246,401),
   (1503718515,398), (1744070623,501), (1757869035,406), (1798602142,390),
   (1834222540,390), (1836690466,395), (1972779708,436), (2007994706,401),
   (2010931218,398), (2087274838,395), (2210735252,425), (2291310326,416),
   (2458078046,433), (2503146670,408), (2527548147,409), (2610317250,406),
   (2634625374,479), (2634849870,422), (2808639806,447), (2832359923,476),
   (2864890435,411), (2890541330,403), (2901513042,452), (2935023518,421),
   (2951734586,438), (3076047186,403), (3093946322,395), (3151489859,394),
   (3234505164,390), (3321747258,394), (3464050782,394), (3531162578,465),
   (3535541974,401), (3537674310,406), (3542940990,454), (3574181278,438),
   (3594850979,425), (3597112978,394), (3789068846,400), (3860443966,416),
   (3928739670,398), (3947989507,395), (4032368627,400), (4042419308,428),
   (4201447336,390)]

def prueba (p : Nat × Nat) :=
  decide (16 ≤ p.2 ∧ p.2 ≤ 501 ∧ iterar p.2 (P p.1) < P p.1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem calculo : datos.all prueba = true := by decide +kernel

theorem familias (h : (t,j) ∈ datos) (q : Nat) :
    j ≤ 501 ∧ iterar j (P (t+2^(j-16)*q)) < P (t+2^(j-16)*q) := by
  obtain ⟨hj,hm,ha⟩ := of_decide_eq_true (List.all_eq_true.mp calculo _ h)
  exact ⟨hm,extender hj ha q⟩

#print axioms familias
end DescensosPiloto
