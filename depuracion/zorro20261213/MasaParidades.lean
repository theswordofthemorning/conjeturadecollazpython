/- Peso 3 por entrada par y 5 por entrada impar, con masa total
   8^h sobre cualquier progresión de paso impar de longitud 2^h. -/
import TiempoTecho
namespace MasaParidades
open Salidas PalabrasExcursion TiempoTecho
variable {a q h n k b : Nat} {f g : Nat → Nat}

def peso : Nat → Nat → Nat
  | 0, _ => 1
  | h+1, x => (if x%2=0 then 3 else 5)*peso h (T x)

theorem separar (f : Nat → Nat) (n : Nat) : suma f (2*n)=
    suma (fun i => f (2*i)) n + suma (fun i => f (2*i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,suma,suma,ih,
        suma,suma]
    omega

theorem veces (b n : Nat) (f : Nat → Nat) :
    suma (fun i => b*f i) n=b*suma f n := by
  induction n with
  | zero => simp [suma]
  | succ n ih => rw [suma,suma,ih,Nat.mul_add]

theorem total (h a q : Nat) (o : q%2=1) :
    suma (fun i => peso h (a+q*i)) (2^h)=8^h := by
  induction h generalizing a q with
  | zero => simp [suma,peso]
  | succ h ih =>
    have tramo (d : Nat) (b : d≤1) :
        suma (fun i => peso (h+1) (a+q*(2*i+d))) (2^h) =
          (if (a+q*d)%2=0 then 3 else 5)*8^h := by
      by_cases p : (a+q*d)%2=0
      · have y (i : Nat) : peso (h+1) (a+q*(2*i+d))=3*peso h (T (a+q*d)+q*i) := by
          have v := ascenso (a:=a) (q:=q) (u:=i) b
          rw [peso,if_pos (by omega : (a+q*(2*i+d))%2=0),
              show T (a+q*(2*i+d))=T (a+q*d)+q*i by unfold T; split <;> omega]
        simp only [y,if_pos p]
        rw [veces,ih _ _ o]
      have y (i : Nat) : peso (h+1) (a+q*(2*i+d))=5*peso h (T (a+q*d)+(3*q)*i) := by
        have v := ascenso (a:=a) (q:=q) (u:=i) b
        rw [peso,if_neg (by omega : (a+q*(2*i+d))%2≠0),
            show T (a+q*(2*i+d))=T (a+q*d)+(3*q)*i by
              rw [Nat.mul_assoc]; unfold T; split <;> omega]
      simp only [y,if_neg p]
      rw [veces,ih _ _ (by omega)]
    have p := tramo 0 (by decide)
    simp only [Nat.add_zero,Nat.mul_zero] at p
    rw [Nat.pow_succ',separar,p,tramo 1 (by decide),Nat.pow_succ']
    split <;> split <;> omega

theorem identidad (h x : Nat) : peso h x*3^(cuenta h x)=3^h*5^(cuenta h x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [peso,cuenta,Nat.pow_succ',Nat.pow_add,Nat.pow_add]
    by_cases a : x%2=0
    · simp only [if_true,a,Nat.pow_zero,Nat.mul_one,Nat.mul_assoc,ih]
    rw [if_neg a,show x%2=1 by omega,Nat.pow_one,Nat.pow_one]
    calc
      _ = 3*5*(peso h (T x)*3^(cuenta h (T x))) := by ac_rfl
      _ = _ := by rw [ih]; ac_rfl

def umbral (k : Nat) := (3^3*5^5)^k

theorem alto (x : Nat) (a : 5*k≤cuenta (8*k) x) : umbral k≤peso (8*k) x := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le a
  have q := identidad (8*k) x
  rw [e] at q
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0<3) (n:=5*k+d))
  rw [q,umbral,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.pow_add 3,Nat.pow_add 5]
  calc
    _ ≤ 3^(3*k)*5^(5*k)*(3^(5*k)*5^d) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by rw [show 8*k=3*k+5*k by omega,Nat.pow_add]; ac_rfl

end MasaParidades
#print axioms MasaParidades.total
#print axioms MasaParidades.identidad
#print axioms MasaParidades.alto
