/- Cota para las seis columnas del patrón, suponiendo la tabla de excesos.
   Una entrada 99 indica imposibilidad. La tabla se coteja en control_patron_uno.py. -/
import CostesSimultaneos
namespace Franjas.Patron
open Costes
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

structure Fila where
  l : Nat
  h : Nat
  extras : List Nat

def fila (a b c d : Nat) (xs : List Nat) : Fila :=
  ⟨escala*a/b, escala*c/d, xs⟩

def filas : List Fila :=
  [fila 1 1 153122387330596864 150094635296999121 [57,19,19,38,19,0],
   fila 153122387330596864 150094635296999121 292057776128 282429536481 [65,19,19,38,19,0],
   fila 292057776128 282429536481 134217728 129140163 [65,19,19,46,19,0],
   fila 134217728 129140163 557056 531441 [46,19,19,27,19,0],
   fila 557056 531441 17 16 [46,27,27,27,27,0],
   fila 17 16 74766790688768 68630377364883 [19,0,0,0,0,0],
   fila 74766790688768 68630377364883 142606336 129140163 [27,0,0,0,0,0],
   fila 142606336 129140163 9 8 [19,0,0,0,0,0],
   fila 9 8 19140298416324608 16677181699666569 [99,19,0,99,0,0],
   fila 19140298416324608 16677181699666569 36507222016 31381059609 [99,27,0,99,0,0],
   fila 36507222016 31381059609 153 128 [99,19,0,99,0,0],
   fila 153 128 9345848836096 7625597484987 [99,19,19,99,0,0],
   fila 9345848836096 7625597484987 17825792 14348907 [99,27,27,99,0,0],
   fila 17825792 14348907 81 64 [99,19,19,99,0,0],
   fila 81 64 2392537302040576 1853020188851841 [99,19,19,19,0,0],
   fila 2392537302040576 1853020188851841 4563402752 3486784401 [99,27,27,27,0,0],
   fila 4563402752 3486784401 1168231104512 847288609443 [99,19,19,19,0,0],
   fila 1168231104512 847288609443 536870912 387420489 [99,27,27,27,0,0],
   fila 536870912 387420489 2228224 1594323 [99,8,8,8,0,0],
   fila 2228224 1594323 729 512 [99,0,0,0,0,0],
   fila 729 512 299067162755072 205891132094649 [19,0,0,0,0,0],
   fila 299067162755072 205891132094649 570425344 387420489 [27,0,0,0,0,0],
   fila 570425344 387420489 262144 177147 [19,0,0,0,0,0],
   fila 262144 177147 3 2 [19,19,19,19,0,0]]

def prueba (v : Fila) (u : Ventana) : Bool :=
  let l := max u.l v.l
  let h := min u.h v.h
  h≤l || primeras.any (cubre l h u.d) ||
    v.extras.all fun x => x==99 || u.d+x≤69

def orden (v : Fila) : Bool :=
  v.extras.length==6 && v.extras[5]? == some 0 &&
  ((List.range 6).all fun j =>
    (v.extras[j]? == some 99) ==
    (8*v.l≥9*escala && ((j==0 && 512*v.h≤729*escala) ||
      (j==3 && 64*v.h≤81*escala))))

theorem columnas : filas.all orden := by decide +kernel

theorem certificado : filas.all fun v => primeras.all (prueba v) := by decide +kernel

theorem cota {A B d x : Nat} {v : Fila} (p : Minimo primeras A B d)
    (hv : v∈filas) (vl : v.l*B<A) (vh : A<v.h*B)
    (hx : x∈v.extras) (posible : x≠99) : d+x≤69 := by
  obtain ⟨u,hu,rfl,ul,uh⟩ := p.1
  have a : max u.l v.l*B<A := by
    by_cases r : u.l≤v.l
    · rw [Nat.max_eq_right r]; exact vl
    rw [Nat.max_eq_left (by omega : v.l≤u.l)]; exact ul
  have b : A<min u.h v.h*B := by
    by_cases r : u.h≤v.h
    · rw [Nat.min_eq_left r]; exact uh
    rw [Nat.min_eq_right (by omega : v.h≤u.h)]; exact vh
  have t := List.all_eq_true.mp (List.all_eq_true.mp certificado v hv) u hu
  simp only [prueba,Bool.or_eq_true,decide_eq_true_eq] at t
  rcases t with (t|t)|t
  · have := Nat.mul_le_mul_right B t
    omega
  · exact False.elim (descarta p a b t)
  have e := List.all_eq_true.mp t x hx
  simpa [posible] using e

#print axioms columnas
#print axioms certificado
#print axioms cota
end Franjas.Patron
