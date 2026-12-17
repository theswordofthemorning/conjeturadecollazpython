/- Sumar la longitud de muchos tramos disjuntos. Sólo se repite
   el coste de los extremos de cada tramo. -/
import CotaPicoPotencia
namespace TramosDisjuntos
open Salidas TiempoTecho PalabrasExcursion SumaParidades CapasPrefijos
open LongitudAcotada LongitudBinomial
variable {h q x n k : Nat} {f : Nat → Nat}

def borde (h : Nat) := 3*h*h+h*(h+1)

def Aparte (f : Nat → Nat) (k n : Nat) := ∀ a b i j, a<k → b<k → i<n → j<n →
    iterar i (f a)=iterar j (f b) → a=b ∧ i=j

theorem tramo (g : 0<x) (b : x<2^h) (p : ∀ i, i<n → iterar i x<2^h)
    (d : Distintos x n) (s : 3^q≤2^h) :
    n≤suma (fun i => coste h q (iterar i x)) n+borde h := by
  have a := BalanceImpares.peso g b p d s
  have t := BalanceImpares.ventanas n x h
  have y := cobrar (fun i => cuenta h (iterar i x)) n q
  have u := LongitudPrefijos.final g p q
  unfold borde
  rw [Nat.mul_assoc 2] at a
  rw [Nat.mul_assoc 3]
  omega

theorem sumarTodo (g : ∀ a, a<k → 0<f a) (b : ∀ a, a<k → f a<2^h)
    (p : ∀ a i, a<k → i<n → iterar i (f a)<2^h) (d : Aparte f k n)
    (s : 3^q≤2^h) : k*n≤bosque q h 0+k*borde h := by
  by_cases e : n=0
  · simp [e]
  let y (u : Nat) := iterar (u%n) (f (u/n))
  have t (u : Nat) (v : u<n*k) : u/n<k :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<n)).mpr (by rwa [Nat.mul_comm])
  have r := inyectiva (coste h q) (g:=y) (l:=n*k) (n:=2^h)
    (fun i v => p _ _ (t i v) (Nat.mod_lt _ (by omega)))
    (by
      intro i j a c l
      obtain ⟨m,u⟩ := d _ _ _ _ (t i (by omega)) (t j c)
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) l
      have v := Nat.mod_add_div i n
      rw [m,u,Nat.mod_add_div] at v
      omega)
  have w := Nat.le_trans r (todas (q:=q) (h:=h) (l:=h) (t:=0) rfl)
  rw [DosPesos.partir,DosPesos.cruzar] at w
  have z : k*n ≤ suma (fun j => suma (fun i => coste h q (y (i+n*j))) n+borde h) k := by
    apply inferior
    intro j v
    have m := tramo (g j v) (b j v) (fun i u => p j i v u)
      (fun i l a c u => by have := (d j j i l v v (by omega) c u).2; omega) s
    refine Nat.le_trans m (Nat.add_le_add_right ?_ _)
    apply comparar
    intro i u
    have o : y (i+n*j)=iterar i (f j) := by
      unfold y
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u,Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt u,Nat.zero_add]
    rw [o]
    exact Nat.le_refl _
  rw [adicion,constante] at z
  exact Nat.le_trans z (Nat.add_le_add_right w _)

end TramosDisjuntos
#print axioms TramosDisjuntos.tramo
#print axioms TramosDisjuntos.sumarTodo
