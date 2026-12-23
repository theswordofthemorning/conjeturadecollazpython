import Mathlib.Tactic.Ring

/- Codex B · Operaciones sobre conjuntos de residuos. Un natural codifica
   un conjunto por sus bits. Sólo se usarán implicaciones desde el bit
   encendido, de modo que una omisión nunca certifique un viajero falso. -/
namespace CodexBFranjasTernarias

def uno (n : ℕ) : ℕ := (1 <<< n)-1

def liston (s t : ℕ) : ℕ → ℕ
| 0 => uno s
| k+1 => let y := liston s t k
         y ||| (y <<< (t <<< k))

def junta : ℕ → ℕ → ℕ → ℕ
| 0,_,x => x
| i+1,k,x =>
  let s := 1 <<< k
  let m := liston s (4*s) i
  junta i (k+1) ((x &&& m) ||| ((x >>> s) &&& (m <<< s)))

def estira : ℕ → ℕ → ℕ → ℕ
| 0,k,x => x &&& liston 1 3 k
| i+1,k,x =>
  let s := 1 <<< i
  let m := liston s (6*s) k
  estira i (k+1) ((x &&& m) ||| ((x <<< (2*s)) &&& (m <<< (3*s))))

def ronda (a b K x : ℕ) : ℕ :=
  let N := 3*K
  let padres := x &&& (x >>> K) &&& (x >>> (2*K))
  let ambos := (x ||| ((estira b 0 padres) <<< 1)) &&& uno N
  (x ||| junta a 0 (ambos ||| (ambos <<< N))) &&& uno N

variable {s t j i k x q r : ℕ}

theorem bit_uno : (uno s).testBit i=true ↔ i<s := by
  rw [uno,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

theorem bit_liston (h : (liston s t k).testBit i=true) : i%t<s := by
  induction k generalizing i with
  | zero =>
    rw [liston,bit_uno] at h
    exact lt_of_le_of_lt (Nat.mod_le _ _) h
  | succ k ih =>
    simp only [liston,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with b|⟨c,b⟩
    · exact ih b
    have d := ih b
    rw [Nat.shiftLeft_eq] at c d
    rwa [←Nat.add_mul_mod_self_left (i-t*2^k) t (2^k),Nat.sub_add_cancel c] at d

theorem banda (_a : s≤t) (b : r<t)
    (h : (liston s t k).testBit (t*q+r)=true) : r<s := by
  have e := bit_liston h
  rwa [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b] at e

theorem par (a : r<2^k) (l : q<2^i) (h : (junta i k x).testBit (2^k*q+r)=true) :
    x.testBit (2*2^k*q+r)=true := by
  induction i generalizing k x q r with
  | zero =>
    have e : q=0 := by rw [pow_zero] at l;omega
    simpa only [junta,e,mul_zero,zero_add] using h
  | succ i ih =>
    let s := 2^k
    let u := q/2
    change r<s at a
    rw [pow_succ'] at l
    have lu : u<2^i := by unfold u;omega
    let m := liston s (4*s) i
    let y := (x &&& m) ||| ((x >>> s) &&& (m <<< s))
    rw [junta,show (1:ℕ) <<< k=s by rw [Nat.shiftLeft_eq,one_mul]] at h
    change (junta i (k+1) y).testBit (s*q+r)=true at h
    change x.testBit (2*s*q+r)=true
    rcases (show q=2*u ∨ q=2*u+1 by unfold u;omega) with e|e
    · have b := ih (k:=k+1) (q:=u) (r:=r) (x:=y)
        (by rw [pow_succ'];change r<2*s;omega) lu
        (by rw [e] at h; rw [show 2^(k+1)*u=s*(2*u) by rw [pow_succ'];unfold s;ring];exact h)
      rw [show 2*2^(k+1)*u=4*s*u by rw [pow_succ'];unfold s;ring] at b
      simp only [y,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
        Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at b
      rcases b with b|⟨_,v,b⟩
      · rw [e,show 2*s*(2*u)=4*s*u by ring];exact b.1
      cases eq_zero_or_pos u with
      | inl g => rw [g,mul_zero] at v;omega
      | inr g =>
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
        rw [hj,show 4*s*(j+1)+r-s=4*s*j+(3*s+r) by rw [mul_add,mul_one];omega] at b
        have t := banda (by omega : s≤4*s) (by omega : 3*s+r<4*s) b
        omega
    · have b := ih (k:=k+1) (q:=u) (r:=s+r) (x:=y)
        (by rw [pow_succ'];change s+r<2*s;omega) lu
        (by rw [e] at h; rw [show 2^(k+1)*u+(s+r)=s*(2*u+1)+r by rw [pow_succ'];unfold s;ring];exact h)
      rw [show 2*2^(k+1)*u=4*s*u by rw [pow_succ'];unfold s;ring] at b
      simp only [y,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
        Bool.or_eq_true,Bool.and_eq_true] at b
      rcases b with b|b
      · have f := banda (by omega : s≤4*s) (by omega : s+r<4*s) b.2
        omega
      rw [e,show 2*s*(2*u+1)+r=s+(4*s*u+(s+r)) by ring]
      exact b.1

theorem lee_par (l : j<2^i) (h : (junta i 0 x).testBit j=true) : x.testBit (2*j)=true := by
  have e := par (k:=0) (r:=0) (x:=x) (by decide) l (by simpa only [pow_zero,one_mul,
    add_zero] using h)
  simpa using e

end CodexBFranjasTernarias
#print axioms CodexBFranjasTernarias.bit_liston
#print axioms CodexBFranjasTernarias.lee_par
