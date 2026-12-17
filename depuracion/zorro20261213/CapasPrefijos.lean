/- Agrupar los orígenes por su longitud binaria. Cada capa puede
   usar todas las palabras del ancho correspondiente como cota. -/
import ArbolPrefijos
namespace CapasPrefijos
open Salidas TiempoTecho PalabrasExcursion SumaParidades LongitudBinomial ArbolPrefijos
variable {x l t h q n : Nat}

def bosque (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | l+1, t => bosque q l (t+1)+arbol q t (l+1) t 0

open Classical in
noncomputable def coste (h q x : Nat) :=
  if 0<x ∧ ∀ j, j≤h → iterar j x<2^h then cargo q (cuenta h x) else 0

theorem multiplicador (j x : Nat) : 3^(cuenta j x)*x≤2^j*iterar j x := by
  induction j generalizing x with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have p : 3^(x%2)*x≤2*T x := by
      by_cases e : x%2=0
      · rw [e]; unfold T; split <;> omega
      rw [show x%2=1 by omega]; unfold T; split <;> omega
    rw [cuenta,Nat.pow_add,Nat.mul_assoc,Nat.pow_succ',iterar]
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ p
      _ = 2*(3^(cuenta j (T x))*T x) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (ih (T x))
      _ = _ := by ac_rfl

theorem prefijo (b : 2^l≤x) (p : ∀ j, j≤h → iterar j x<2^h) (e : h=l+1+t)
    (i : Nat) (g : i≤l+1) : 3^(0+cuenta i x)<2^(t+i+1) := by
  rw [Nat.zero_add]
  apply Nat.lt_of_mul_lt_mul_right (a:=2^l)
  calc
    _ ≤ 3^(cuenta i x)*x := Nat.mul_le_mul_left _ b
    _ ≤ _ := multiplicador i x
    _ < 2^i*2^h := Nat.mul_lt_mul_of_pos_left (p i (by omega)) (Nat.pow_pos (by decide))
    _ = _ := by rw [← Nat.pow_add,← Nat.pow_add,show i+h=t+i+1+l by omega]

theorem capa (b : 2^l≤x) (e : h=l+1+t) :
    coste h q x≤camino q t (l+1) t 0 x := by
  unfold coste
  split
  next p =>
    rw [aceptado (prefijo b p.2 e),Nat.zero_add]
    have u (y m : Nat) : cuenta m y≤m := by
      induction m with
      | zero => exact Nat.le_refl _
      | succ m ih => rw [BalanceImpares.anadir]; omega
    rw [e,ContraccionParidades.suma]
    unfold cargo
    have := u (iterar (l+1) x) t
    omega
  exact Nat.zero_le _

theorem partir (f : Nat → Nat) (b n : Nat) :
    suma f (b+n)=suma f b+suma (fun i => f (b+i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,suma,ih]
    simp only [suma,Nat.add_assoc]

theorem todas (e : h=l+t) :
    suma (coste h q) (2^l)≤bosque q l t := by
  induction l generalizing t with
  | zero =>
    have v : coste h q 0=0 := by unfold coste; simp
    simp [suma,v,bosque]
  | succ l ih =>
    have a := ih (t:=t+1) (by omega)
    have g : suma (fun i => coste h q (2^l+i)) (2^l)≤arbol q t (l+1) t 0 := by
      have p := ArbolPrefijos.total (l+1) t 0 q t 0 1 (by decide)
      simp only [Nat.one_mul,Nat.zero_add] at p
      rw [← p]
      have u := inyectiva (fun x => camino q t (l+1) t 0 x)
        (g:=fun i => 2^l+i) (l:=2^l) (n:=2^(l+1))
        (fun i v => by rw [Nat.pow_succ]; omega)
        (fun i j w v => by omega)
      exact Nat.le_trans (comparar fun i _ => capa (by omega) e) u
    rw [Nat.pow_succ,Nat.mul_two,partir,bosque]
    exact Nat.add_le_add a g

end CapasPrefijos
#print axioms CapasPrefijos.multiplicador
#print axioms CapasPrefijos.prefijo
#print axioms CapasPrefijos.capa
#print axioms CapasPrefijos.todas
