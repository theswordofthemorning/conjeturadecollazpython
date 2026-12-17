/- La cota de prefijos descarta del cargo las últimas h posiciones
   donde una ventana puede rebasar el final del tramo. -/
import CapasPrefijos
import PlazoBinomial
namespace LongitudPrefijos
open Salidas TiempoTecho PalabrasExcursion SumaParidades CapasPrefijos
open LongitudAcotada LongitudBinomial
variable {h q x n M : Nat}

def limite (h q : Nat) := bosque q h 0+3*h*h+h*(h+1)

theorem final (g : 0<x) (p : ∀ i, i<n → iterar i x<2^h) (q : Nat) :
    suma (fun i => cargo q (cuenta h (iterar i x))) n ≤
      suma (fun i => coste h q (iterar i x)) n + h*(h+1) := by
  let f (i : Nat) := cargo q (cuenta h (iterar i x))
  let b (i : Nat) := coste h q (iterar i x)
  have a (i : Nat) (t : i<n-h) : f i=b i := by
    unfold f b coste
    rw [if_pos]
    exact ⟨TerminalesHuella.positivo g _,fun j u => by rw [← sumar]; exact p _ (by omega)⟩
  have y (i : Nat) : f i≤h+1 := by
    have v (m : Nat) : cuenta m (iterar i x)≤m := by
      induction m with
      | zero => exact Nat.le_refl _
      | succ m ih => rw [BalanceImpares.anadir]; omega
    have := v h
    unfold f cargo
    omega
  let d := min n h
  have r : n=n-h+d := by unfold d; omega
  have u : suma (fun i => f (n-h+i)) d≤h*(h+1) := by
    have z : suma (fun i => f (n-h+i)) d≤suma (fun _ => h+1) d :=
      comparar (fun i _ => y _)
    rw [constante] at z
    exact Nat.le_trans z (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))
  have t : suma f (n-h)≤suma b (n-h) :=
    comparar fun i v => Nat.le_of_eq (a i v)
  change suma f n≤suma b n+h*(h+1)
  conv => lhs; rw [r,partir]
  conv => rhs; lhs; rw [r,partir]
  omega

theorem longitud (g : 0<x) (b : x<2^h) (p : ∀ i, i<n → iterar i x<2^h)
    (d : Distintos x n) (s : 3^q≤2^h) : n≤LongitudPrefijos.limite h q := by
  have a := BalanceImpares.peso g b p d s
  have t := BalanceImpares.ventanas n x h
  have y := cobrar (fun i => cuenta h (iterar i x)) n q
  have u := final g p q
  have v := inyectiva (g:=fun i => iterar i x) (coste h q) p d
  have e := todas (q:=q) (h:=h) (l:=h) (t:=0) rfl
  unfold LongitudPrefijos.limite
  rw [Nat.mul_assoc 2] at a
  rw [Nat.mul_assoc 3]
  omega

def mejor (h q : Nat) := min (LongitudBinomial.limite h q) (LongitudPrefijos.limite h q)

theorem repite (a : 0<x) (b : x≤M) (c : PlazoBinomial.ajuste M h q)
    (p : ∀ i, i≤mejor h q+h → PrimeraMarca.Limpio M (iterar i x)) :
    ∃ i j, i<j ∧ j≤mejor h q ∧ iterar i x=iterar j x := by
  have v := PlazoMarca.localGeneral (L:=mejor h q) b c.1 p
  apply Classical.byContradiction
  intro e
  have w : Distintos x (mejor h q+1) := fun i j g u y => e ⟨i,j,g,by omega,y⟩
  have t := LongitudPrefijos.longitud a (v 0 (by omega)) (fun i l => v i (by omega)) w c.2
  have r := LongitudBinomial.longitud a (v 0 (by omega)) (fun i l => v i (by omega)) w c.2
  unfold mejor at r t
  omega

theorem detectar (a : 0<x) (b : x≤M) (c : PlazoBinomial.ajuste M h q)
    (t : PrimeraMarca.Evento M (iterar i x) z)
    (v : ∀ j, j<i → PrimeraMarca.Limpio M (iterar j x)) :
    i≤mejor h q+h := by
  apply Nat.le_of_not_lt
  intro g
  obtain ⟨j,l,r,u,w⟩ := repite a b c (fun m y => v m (by omega))
  have p : Antes x (iterar i x) i := by
    intro k d e
    have y := v k d
    rw [e] at y
    exact y z t
  exact sinVuelta (show iterar i x=iterar i x from rfl) p r (by omega) w

end LongitudPrefijos
#print axioms LongitudPrefijos.final
#print axioms LongitudPrefijos.longitud
#print axioms LongitudPrefijos.repite
#print axioms LongitudPrefijos.detectar
