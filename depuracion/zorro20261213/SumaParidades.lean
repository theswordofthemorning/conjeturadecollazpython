/- Presupuesto para puntos distintos y ventanas desplazadas. -/
import MasaParidades
namespace SumaParidades
open Salidas TiempoTecho MasaParidades
variable {a k h n b l : Nat} {f g u : Nat → Nat}

theorem comparar (r : ∀ i, i<n → f i≤g i) : suma f n≤suma g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [suma,suma]
    exact Nat.add_le_add (ih (fun i t => r i (by omega))) (r n (by omega))

theorem omitir (u : Nat → Nat) (a n : Nat) :
    suma (fun j => if j=a then 0 else u j) n+(if a<n then u a else 0)=suma u n := by
  induction n with
  | zero => simp [suma]
  | succ n ih =>
    rw [suma,suma]
    by_cases h : n=a
    · subst a; simp only [if_true,if_neg (Nat.lt_irrefl n),if_pos (Nat.lt_succ_self n)] at *
      omega
    rw [if_neg h]
    split at ih <;> split <;> omega

theorem inyectiva (f : Nat → Nat) (a : ∀ i, i<l → g i<n)
    (b : ∀ i j, i<j → j<l → g i≠g j) : suma (fun i => f (g i)) l≤suma f n := by
  induction l generalizing f with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    let u (j : Nat) := if j=g l then 0 else f j
    have h := ih u (fun i v => a i (by omega)) (fun i j v t => b i j v (by omega))
    have c : suma (fun i => f (g i)) l≤suma (fun i => u (g i)) l :=
      comparar fun i v => by dsimp [u]; rw [if_neg (b i l v (by omega))]; exact Nat.le_refl _
    have v := omitir f (g l) n
    rw [if_pos (a l (by omega))] at v
    rw [suma,← v]
    exact Nat.add_le_add_right (Nat.le_trans c h) _

theorem adicion (f g : Nat → Nat) (l : Nat) :
    suma (fun i => f i+g i) l=suma f l+suma g l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [suma,suma,suma,ih]; omega

theorem constante (b l : Nat) : suma (fun _ => b) l=l*b := by
  induction l with
  | zero => rw [suma,Nat.zero_mul]
  | succ l ih => rw [suma,ih,Nat.succ_mul]

theorem inferior (f : Nat → Nat) (b : Nat) (a : ∀ i, i<l → b≤f i) : l*b≤suma f l := by
  rw [← constante]
  exact comparar a

theorem termino (f : Nat → Nat) (g : a<n) : f a≤suma f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [suma]
    by_cases h : a=n
    · subst a; omega
    have := ih (by omega)
    omega

theorem ventanas (v : Nat → Nat → Nat) (b : Nat) (r : ∀ j, j<h → suma (fun i => v i j) l≤b) :
    suma (fun i => suma (v i) h) l≤h*b := by
  induction h with
  | zero =>
    simp only [suma,constante,Nat.mul_zero,Nat.zero_mul,Nat.le_refl]
  | succ h ih =>
    have q := ih (fun j e => r j (by omega))
    have y := r h (by omega)
    have w (i : Nat) : suma (v i) (h+1)=suma (v i) h+v i h := rfl
    simp only [w]
    rw [adicion,Nat.succ_mul]
    exact Nat.add_le_add q y

end SumaParidades
#print axioms SumaParidades.inyectiva
#print axioms SumaParidades.ventanas
