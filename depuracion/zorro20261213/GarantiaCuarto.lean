/- Las entradas de la tabla cuentan las extensiones adicionales en 81. -/
import GarantiaTreinta
namespace RamaImpar.Fraccion
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

def extras30 (k : Nat) :=
  790920*vivas 30 19 k +
  4092169*vivas 30 20 k +
  4283981*vivas 30 21 k +
  2721672*vivas 30 22 k +
  1299528*vivas 30 23 k +
  487554*vivas 30 24 k +
  143866*vivas 30 25 k +
  32962*vivas 30 26 k +
  5694*vivas 30 27 k +
  700*vivas 30 28 k +
  55*vivas 30 29 k +
  1*vivas 30 30 k

def extras31 (k : Nat) :=
  4883089*vivas 31 20 k +
  8376150*vivas 31 21 k +
  7005653*vivas 31 22 k +
  4021200*vivas 31 23 k +
  1787082*vivas 31 24 k +
  631420*vivas 31 25 k +
  176828*vivas 31 26 k +
  38656*vivas 31 27 k +
  6394*vivas 31 28 k +
  755*vivas 31 29 k +
  56*vivas 31 30 k +
  1*vivas 31 31 k

def extras32 (k : Nat) :=
  13259239*vivas 32 21 k +
  15381803*vivas 32 22 k +
  11026853*vivas 32 23 k +
  5808282*vivas 32 24 k +
  2418502*vivas 32 25 k +
  808248*vivas 32 26 k +
  215484*vivas 32 27 k +
  45050*vivas 32 28 k +
  7149*vivas 32 29 k +
  811*vivas 32 30 k +
  57*vivas 32 31 k +
  1*vivas 32 32 k

def Ampliada (T A G : Nat) : Prop :=
  1090*(9*T) ≤ 10000*(9*A+G) ∧ 320*(9*T) ≤ 10000*G ∧
  444*(9*T) ≤ 10000*G+444*(9*A)

theorem amplia32 (k : Nat) : Ampliada (clases32 k) (unidas32 k) (extras32 k) := by
  have a := cociente (p:=171) (q:=100) (by decide +kernel) (by decide) 32
  have a21 : 21900*vivas 32 22 k ≤ 83790*vivas 32 21 k := a 21 k
  have a22 : 49000*vivas 32 23 k ≤ 130131*vivas 32 22 k := a 22 k
  have a23 : 76100*vivas 32 24 k ≤ 176472*vivas 32 23 k := a 23 k
  have a24 : 103200*vivas 32 25 k ≤ 222813*vivas 32 24 k := a 24 k
  have a25 : 130300*vivas 32 26 k ≤ 269154*vivas 32 25 k := a 25 k
  have a26 : 157400*vivas 32 27 k ≤ 315495*vivas 32 26 k := a 26 k
  have a27 : 184500*vivas 32 28 k ≤ 361836*vivas 32 27 k := a 27 k
  have a28 : 211600*vivas 32 29 k ≤ 408177*vivas 32 28 k := a 28 k
  have a29 : 238700*vivas 32 30 k ≤ 454518*vivas 32 29 k := a 29 k
  have a30 : 265800*vivas 32 31 k ≤ 500859*vivas 32 30 k := a 30 k
  have a31 : 292900*vivas 32 32 k ≤ 547200*vivas 32 31 k := a 31 k
  unfold Ampliada clases32 unidas32 extras32
  refine ⟨?_,?_,?_⟩
  · have suma := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9956258 a21)
        (Nat.mul_le_mul_left 4255706 a22))
        (Nat.mul_le_mul_left 1445751 a23))
        (Nat.mul_le_mul_left 398883 a24))
        (Nat.mul_le_mul_left 89153 a25))
        (Nat.mul_le_mul_left 15922 a26))
        (Nat.mul_le_mul_left 2318 a27))
        (Nat.mul_le_mul_left 297 a28))
        (Nat.mul_le_mul_left 39 a29))
        (Nat.mul_le_mul_left 6 a30))
        (Nat.mul_le_mul_left 1 a31))
    clear a a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
    omega
  · have suma := (Nat.add_le_add (Nat.mul_le_mul_left 2 a30)
        (Nat.mul_le_mul_left 1 a31))
    clear a a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
    omega
  · have suma := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 a25)
        (Nat.mul_le_mul_left 57 a26))
        (Nat.mul_le_mul_left 31 a27))
        (Nat.mul_le_mul_left 15 a28))
        (Nat.mul_le_mul_left 7 a29))
        (Nat.mul_le_mul_left 3 a30))
        (Nat.mul_le_mul_left 1 a31))
    clear a a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
    omega

theorem amplia30 (k : Nat) : Ampliada (clases30 k) (unidas30 k) (extras30 k) := by
  have p30 (j : Nat) : extras30 (j+1)=extras31 j := by
    have g : vivas 31 19 j=0 := fuera (by decide) j
    unfold extras30 extras31
    simp +decide [vivas,g]
    omega
  have p31 (j : Nat) : extras31 (j+1)=extras32 j := by
    have g : vivas 32 20 j=0 := fuera (by decide) j
    unfold extras31 extras32
    simp +decide [vivas,g]
    omega
  cases k with
  | zero => unfold Ampliada; decide +kernel
  | succ k =>
    rw [(pasa30 k).1,(pasa30 k).2.2,p30]
    cases k with
    | zero => unfold Ampliada; decide +kernel
    | succ k =>
      rw [(pasa31 k).1,(pasa31 k).2.2,p31]
      exact amplia32 k

#print axioms amplia32
#print axioms amplia30
end RamaImpar.Fraccion
