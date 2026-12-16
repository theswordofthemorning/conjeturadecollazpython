/- Las entradas de la tabla cuentan las visitas heredadas del corte 16 en las ramas sin F₂. -/
import GarantiaTreinta
namespace RamaImpar.Fraccion
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

def nuevas30 (k : Nat) :=
  1113170998131*vivas 30 19 k +
  5760922625340*vivas 30 20 k +
  6032485320603*vivas 30 21 k +
  3830045782110*vivas 30 22 k +
  1826225949280*vivas 30 23 k +
  683989868873*vivas 30 24 k +
  201480750110*vivas 30 25 k +
  46092437011*vivas 30 26 k +
  7952010891*vivas 30 27 k +
  976547148*vivas 30 28 k +
  78027724*vivas 30 29 k +
  2783621*vivas 30 30 k

def nuevas31 (k : Nat) :=
  6874093623471*vivas 31 20 k +
  11793407945943*vivas 31 21 k +
  9862531102713*vivas 31 22 k +
  5656271731390*vivas 31 23 k +
  2510215818153*vivas 31 24 k +
  885470618983*vivas 31 25 k +
  247573187121*vivas 31 26 k +
  54044447902*vivas 31 27 k +
  8928558039*vivas 31 28 k +
  1054574872*vivas 31 29 k +
  80811345*vivas 31 30 k +
  2783621*vivas 31 31 k

def nuevas32 (k : Nat) :=
  18667501569414*vivas 32 21 k +
  21655939048656*vivas 32 22 k +
  15518802834103*vivas 32 23 k +
  8166487549543*vivas 32 24 k +
  3395686437136*vivas 32 25 k +
  1133043806104*vivas 32 26 k +
  301617635023*vivas 32 27 k +
  62973005941*vivas 32 28 k +
  9983132911*vivas 32 29 k +
  1135386217*vivas 32 30 k +
  83594966*vivas 32 31 k +
  2783621*vivas 32 32 k

def Refuerzo (T A G : Nat) : Prop :=
  1772*(4782969*T) ≤ 10000*(4782969*A+G) ∧
  1175*(4782969*T) ≤ 10000*G+1175*(4782969*A)

theorem refuerza32 (k : Nat) : Refuerzo (clases32 k) (unidas32 k) (nuevas32 k) := by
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
  unfold Refuerzo clases32 unidas32 nuevas32
  constructor
  · have suma := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4922174275563 a21)
        (Nat.mul_le_mul_left 2099177075377 a22))
        (Nat.mul_le_mul_left 714117582212 a23))
        (Nat.mul_le_mul_left 197517133686 a24))
        (Nat.mul_le_mul_left 44286833525 a25))
        (Nat.mul_le_mul_left 7932839533 a26))
        (Nat.mul_le_mul_left 1152387601 a27))
        (Nat.mul_le_mul_left 143562232 a28))
        (Nat.mul_le_mul_left 16800948 a29))
        (Nat.mul_le_mul_left 1740141 a30))
        (Nat.mul_le_mul_left 49645 a31))
    clear a a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
    omega
  · have suma := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2337323706 a23)
        (Nat.mul_le_mul_left 1359482856 a24))
        (Nat.mul_le_mul_left 491690816 a25))
        (Nat.mul_le_mul_left 130413968 a26))
        (Nat.mul_le_mul_left 25935128 a27))
        (Nat.mul_le_mul_left 3831370 a28))
        (Nat.mul_le_mul_left 406477 a29))
        (Nat.mul_le_mul_left 28374 a30))
        (Nat.mul_le_mul_left 901 a31))
    clear a a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31
    omega

theorem refuerza30 (k : Nat) : Refuerzo (clases30 k) (unidas30 k) (nuevas30 k) := by
  have p30 (j : Nat) : nuevas30 (j+1)=nuevas31 j := by
    have g : vivas 31 19 j=0 := fuera (by decide) j
    unfold nuevas30 nuevas31
    simp +decide [vivas,g]
    omega
  have p31 (j : Nat) : nuevas31 (j+1)=nuevas32 j := by
    have g : vivas 32 20 j=0 := fuera (by decide) j
    unfold nuevas31 nuevas32
    simp +decide [vivas,g]
    omega
  cases k with
  | zero => unfold Refuerzo; decide +kernel
  | succ k =>
    rw [(pasa30 k).1,(pasa30 k).2.2,p30]
    cases k with
    | zero => unfold Refuerzo; decide +kernel
    | succ k =>
      rw [(pasa31 k).1,(pasa31 k).2.2,p31]
      exact refuerza32 k

#print axioms refuerza32
#print axioms refuerza30
end RamaImpar.Fraccion
