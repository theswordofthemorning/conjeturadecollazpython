/- El coste de los extremos de la ventana desaparece y se paga
   la suma sólo una vez por la unión de todas las órbitas. -/
import UnionCiclos
namespace SumaPeriodos
open Salidas TiempoTecho PalabrasExcursion UnionCiclos LongitudBinomial
open CapasPrefijos SumaParidades
variable {n h q : Nat} {f v : Nat → Nat}

theorem balance (p : Ciclos f v n (2^h)) (s : 3^q≤2^h) :
    q*n≤h*impares f n+h*h := by
  have a := Nat.pow_le_pow_left (razon p (Nat.pow_pos (by decide))) h
  have t := Nat.pow_le_pow_left s n
  rw [← Nat.pow_mul,← Nat.pow_mul 2,Nat.mul_comm h n,Nat.pow_mul 2] at t
  have w : 3^(q*n)≤3^(h*impares f n+h*h) := by
    apply Nat.le_trans (Nat.le_trans t a)
    rw [Nat.mul_pow,Nat.pow_add,Nat.mul_comm h (impares f n),Nat.pow_mul 3 (impares f n),
      ← Nat.pow_mul 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  apply Nat.le_of_not_lt
  intro b
  have := Nat.pow_le_pow_right (by decide : 0<3)
    (show h*impares f n+h*h+1≤q*n by omega)
  rw [Nat.pow_succ] at this
  have := Nat.pow_pos (n:=h*impares f n+h*h) (by decide : 0<3)
  omega

theorem carga (p : Ciclos f v n (2^h)) (s : 3^q≤2^h) :
    n≤h*h+suma (fun i => cargo q (cuenta h (f i))) n := by
  have a := balance p s
  have t := vueltas p h
  have y := cobrar (fun i => cuenta h (f i)) n q
  omega

theorem prefijos (p : Ciclos f v n (2^h)) (s : 3^q≤2^h) :
    n≤h*h+bosque q h 0 := by
  have a := carga p s
  have b : suma (fun i => cargo q (cuenta h (f i))) n≤suma (fun i => coste h q (f i)) n := by
    apply comparar
    intro i t
    unfold coste
    rw [if_pos ⟨p.positivos i t,fun j _ => interior p j i t⟩]
    exact Nat.le_refl _
  have w := inyectiva (coste h q) p.menores p.distintos
  have y := todas (q:=q) (h:=h) (l:=h) (t:=0) rfl
  omega

theorem binomial (p : Ciclos f v n (2^h)) (s : 3^q≤2^h) :
    n≤h*h+SumaBinomial.total h (cargo q) := by
  have a := carga p s
  have b := inyectiva (fun x => cargo q (cuenta h x)) p.menores p.distintos
  rw [SumaBinomial.naturales h (cargo q)] at b
  omega

theorem sumaPeriodos (p : Ciclos f v n (2^h)) (s : 3^q≤2^h) :
    n≤h*h+min (SumaBinomial.total h (cargo q)) (bosque q h 0) := by
  have := binomial p s
  have := prefijos p s
  omega

end SumaPeriodos
#print axioms SumaPeriodos.balance
#print axioms SumaPeriodos.carga
#print axioms SumaPeriodos.sumaPeriodos
