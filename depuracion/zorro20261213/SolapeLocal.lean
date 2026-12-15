/- Suma sobre los comienzos consecutivos de ventanas de longitud L.
   Se escala cada peso por 2^s antes de aplicar la cota a la suma. -/
import ParejasLocales
namespace Franjas.Parejas
set_option maxHeartbeats 4000000

def suma (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => suma f n + f n

theorem media {f : Nat → Int} {b s : Nat} (n : Nat) :
    ((2^b : Nat) : Int) * (suma f n - (n:Int)*((b:Int)-s)) ≤
    suma (fun i => ((2^(f i+s).toNat : Nat) : Int)) n := by
  induction n with
  | zero => simp [suma]
  | succ n ih =>
    have h : ((2^b : Nat) : Int) * (f n - ((b:Int)-s)) ≤ ↑(2^(f n+s).toNat : Nat) := by
      by_cases a : f n+s≤b
      · have := Int.mul_le_mul_of_nonneg_left (by omega : f n-((b:Int)-s)≤0)
          (Int.natCast_nonneg (2^b))
        rw [Int.mul_zero] at this
        exact Int.le_trans this (Int.natCast_nonneg _)
      let k := (f n+s).toNat-b
      have p : (f n+s).toNat = b+k := by unfold k; omega
      have q : f n-((b:Int)-s)=(k:Int) := by omega
      rw [q,p,Nat.pow_add,←Int.natCast_mul]
      exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))
    rw [suma,suma,Int.natCast_succ,Int.add_mul,Int.one_mul,
      show suma f n+f n-((n:Int)*((b:Int)-s)+((b:Int)-s)) =
        suma f n-(n:Int)*((b:Int)-s)+(f n-((b:Int)-s)) by omega,Int.mul_add]
    omega

theorem ponderada {f : Nat → Int} {b s n D : Nat}
    (h : suma (fun i => ((2^(f i+s).toNat : Nat) : Int)) n ≤ ↑(2^b*D : Nat)) :
    suma f n ≤ (n:Int)*((b:Int)-s)+D := by
  have u := Int.le_trans (media (b:=b) (s:=s) (f:=f) n) h
  rw [Int.natCast_mul] at u
  have := Int.le_of_mul_le_mul_left u (Int.ofNat_lt.mpr (Nat.two_pow_pos b))
  omega

theorem parte (f : Nat → Int) (n m : Nat) :
    suma f (n+m) = suma f n + suma (fun i => f (n+i)) m := by
  induction m with
  | zero => simp [suma]
  | succ m ih => rw [←Nat.add_assoc,suma,ih,suma,Int.add_assoc]

theorem resta (f g : Nat → Int) (m : Nat) :
    suma (fun i => f i-g i) m = suma f m - suma g m := by
  induction m with
  | zero => simp [suma]
  | succ m ih => rw [suma,ih,suma,suma]; omega

theorem solape (f : Nat → Int) (m l : Nat) :
    suma (fun i => f (l+i)-f i) m = suma (fun i => f (m+i)-f i) l := by
  have h := parte f m l
  rw [Nat.add_comm,parte] at h
  rw [resta,resta]
  omega

theorem menor {f g : Nat → Int} {m : Nat} {c : Int} (h : ∀ j<m, f j ≤ g j+c) :
    suma f m ≤ suma g m + m*c := by
  induction m with
  | zero => simp [suma]
  | succ m ih =>
    have u := ih fun j b => h j (by omega)
    have v := h m (by omega)
    rw [suma,suma,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem desde {f : Nat → Int} {l : Nat} {c : Int} (h : ∀ k<l, c≤f k) :
    (l:Int)*c ≤ suma f l := by
  induction l with
  | zero => simp [suma]
  | succ l ih =>
    have u := ih fun j b => h j (by omega)
    have v := h l (by omega)
    rw [suma,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

-- X k es la puntuación del prefijo de longitud k del tramo.
-- En una ventana contada por separado falta a lo sumo un enlace del prefijo.
theorem deslizar {X f : Nat → Int} {D L M : Nat} {e : Int}
    (d : D=M+L+21) (x : X 0=0)
    (pasos : ∀ a b, a≤b → b≤D → X b-X a≤9*((b:Int)-a))
    (enlace : ∀ j<M, X (21+(L+j))-X (21+j) ≤ f j+e) :
    (L:Int)*(X D - 9*(L+21:Int)) ≤ suma f M + M*e := by
  have h := menor (f:=fun i => X (21+(L+i))-X (21+i)) enlace
  rw [solape (fun k => X (21+k)) M L] at h
  apply Int.le_trans _ h
  apply desde
  intro j hj
  have u := pasos 0 (21+j) (by omega) (by omega)
  have v := pasos (21+(M+j)) D (by omega) (by omega)
  rw [x] at u
  omega

#print axioms media
#print axioms ponderada
#print axioms solape
#print axioms deslizar
end Franjas.Parejas
