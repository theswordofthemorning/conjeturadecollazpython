/- Primera realización simultánea de dos filas de la tabla.
   El cálculo de inversas sólo propone testigos. La verificación
   finita evalúa las dos progresiones y las cotas en el núcleo. -/
import TablaArcoY
namespace MinimoParY
open ArcoY TablaArcoY

def inv : Nat → Nat
  | 0 => 2579
  | 1 => 2225
  | 2 => 2107
  | 3 => 3433
  | 4 => 3875
  | _ => 2657

def entrada (a b q : Nat) := (dato a b).1+2^(a+6+b)*q
def salida (a b q : Nat) := (dato a b).2+3^(a+3)*q

def primero (a b e c : Nat) :=
  let d := 2^(e+6+c)
  ((dato e c).1+d-(dato a b).2%d)*inv a%d

def segundo (a b e c : Nat) :=
  (salida a b (primero a b e c) - (dato e c).1)/2^(e+6+c)

def necesario (t : Nat) : Nat :=
  if t≤9 then 664 else if t≤13 then 936 else if t≤15 then 14440
  else if t≤16 then 21080 else if t≤17 then 121601 else if t≤18 then 126056
  else if t≤19 then 1928225 else 19034858

def Control (a b e c : Nat) : Prop :=
  let q := primero a b e c
  let r := segundo a b e c
  q<2^(e+6+c) ∧ salida a b q=entrada e c r ∧
    necesario (a+6+b+(e+3)) ≤ max (entrada a b q) (max (salida a b q) (salida e c r))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem datos : ∀ i j : Fin 12, Control (i.val/2) (i.val%2) (j.val/2) (j.val%2) := by
  unfold Control
  decide

variable {a b e c p n m q r : Nat}

theorem menor (u : a≤5) (w : b≤1) (f : e≤5) (g : c≤1)
    (x : salida a b q=entrada e c r) :
    primero a b e c≤q ∧ segundo a b e c≤r ∧
    necesario (a+6+b+(e+3)) ≤ max (entrada a b q) (max (salida a b q) (salida e c r)) := by
  have k := datos ⟨2*a+b,by omega⟩ ⟨2*e+c,by omega⟩
  change Control ((2*a+b)/2) ((2*a+b)%2) ((2*e+c)/2) ((2*e+c)%2) at k
  rw [show (2*a+b)/2=a by omega,show (2*a+b)%2=b by omega,
    show (2*e+c)/2=e by omega,show (2*e+c)%2=c by omega] at k
  obtain ⟨l,t,y⟩ := k
  let i := primero a b e c
  let j := segundo a b e c
  have d : 2^(e+6+c) ∣ i-q := by
    have z : salida a b i-salida a b q=entrada e c j-entrada e c r := by rw [t,x]
    unfold salida entrada at z
    rw [Nat.add_sub_add_left,Nat.add_sub_add_left,← Nat.mul_sub,← Nat.mul_sub] at z
    apply ((show Nat.Coprime 2 3 by decide).pow_left (e+6+c) |>.pow_right (a+3)).dvd_of_dvd_mul_left
    exact ⟨j-r,z⟩
  have h : i≤q := by
    have := Nat.eq_zero_of_dvd_of_lt d (show i-q<2^(e+6+c) by unfold i;omega)
    omega
  have h1 : salida a b i≤salida a b q := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  have h2 : entrada a b i≤entrada a b q := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  have h3 : j≤r := by
    have z : entrada e c j≤entrada e c r := by rw [← t,← x];exact h1
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left z) (Nat.two_pow_pos _)
  have h4 : salida e c j≤salida e c r := Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _
  have mono {x y u v : Nat} (i : x≤u) (j : y≤v) : max x y≤max u v := by omega
  exact ⟨h,h3,Nat.le_trans y (mono h2 (mono h1 h4))⟩

theorem minimo (u : Arco a b p n) (v : Arco e c n m) :
    necesario (a+6+b+(e+3))≤max p (max n m) := by
  obtain ⟨q,i,j⟩ := (tabla u.1 u.2.1).mp u
  obtain ⟨r,k,l⟩ := (tabla v.1 v.2.1).mp v
  have t := menor u.1 u.2.1 v.1 v.2.1 (q:=q) (r:=r) (j.symm.trans k)
  rw [i,j,l]
  exact t.2.2

end MinimoParY
#print axioms MinimoParY.datos
#print axioms MinimoParY.minimo
