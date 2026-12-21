import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/- Palabras en orden cronológico. true designa el paso impar.
   La parte afín se escribe en la coordenada x+1. Aquí una palabra
   puede actuar en un racional aun sin respetar paridades. -/
namespace TramoFinal
abbrev Pal := List Bool

def unos : Pal → ℕ
  | [] => 0
  | true :: v => unos v + 1
  | false :: v => unos v

def ceros : Pal → ℕ
  | [] => 0
  | true :: v => ceros v
  | false :: v => ceros v + 1

def aporte : Pal → ℕ
  | [] => 0
  | true :: v => 2 * aporte v
  | false :: v => 2 * aporte v + 3 ^ unos v

def I (n : ℕ) : Pal := List.replicate n true
def O (n : ℕ) : Pal := List.replicate n false

variable {u v w : Pal} {m n : ℕ}

theorem largo (v : Pal) : unos v + ceros v = v.length := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> simp only [unos,ceros,List.length_cons] <;> omega

@[simp] theorem unos_suma (v w : Pal) : unos (v++w) = unos v + unos w := by
  induction v with
  | nil => simp [unos]
  | cons b v ih =>
    cases b <;> simp only [List.cons_append,unos,ih]
    omega

@[simp] theorem ceros_suma (v w : Pal) : ceros (v++w) = ceros v + ceros w := by
  have l := largo (v++w)
  rw [unos_suma,List.length_append] at l
  have := largo v
  have h := largo w
  omega

theorem aporta_suma (v w : Pal) :
    aporte (v++w) = 3^unos w * aporte v + 2^v.length * aporte w := by
  induction v with
  | nil => simp [aporte]
  | cons b v ih =>
    cases b <;> simp only [List.cons_append,List.length_cons,aporte,unos_suma,ih,
      pow_succ,pow_add] <;> ring

@[simp] theorem largo_I (n : ℕ) : (I n).length = n := List.length_replicate
@[simp] theorem largo_O (n : ℕ) : (O n).length = n := List.length_replicate

theorem I_sig (n : ℕ) : I (n+1) = true :: I n := List.replicate_succ
theorem O_sig (n : ℕ) : O (n+1) = false :: O n := List.replicate_succ

theorem I_suma (m n : ℕ) : I (m+n) = I m ++ I n := by
  induction m with
  | zero => simp [I]
  | succ m ih => rw [Nat.succ_add,I_sig,ih,I_sig,List.cons_append]

@[simp] theorem unos_I (n : ℕ) : unos (I n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [I_sig,unos,ih]

@[simp] theorem ceros_I (n : ℕ) : ceros (I n) = 0 := by
  have h := largo (I n)
  simp at h
  exact h

@[simp] theorem unos_O (n : ℕ) : unos (O n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [O_sig,unos,ih]

@[simp] theorem ceros_O (n : ℕ) : ceros (O n) = n := by
  simpa using largo (O n)

@[simp] theorem aporte_I (n : ℕ) : aporte (I n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [I_sig,aporte,ih,mul_zero]

theorem prefijo (n : ℕ) (v : Pal) : aporte (I n ++ v) = 2^n * aporte v := by
  simp [aporta_suma]

theorem sin_ceros (h : ceros v = 0) : v = I v.length := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b
    · simp [ceros] at h
    · rw [List.length_cons,I_sig,← ih h]

theorem cota (v : Pal) :
    aporte v + 3^unos v ≤ 2^ceros v * 3^unos v := by
  induction v with
  | nil => simp [aporte,unos,ceros]
  | cons b v ih =>
    cases b <;> simp only [aporte,unos,ceros,pow_succ]
    · linarith
    · linarith [Nat.zero_le (aporte v)]

theorem chica (v : Pal) : aporte v < 3^v.length := by
  have h := cota v
  have h₁ : 0 < 3^unos v := by positivity
  have h₂ : 2^ceros v * 3^unos v ≤ (3:ℕ)^v.length := by
    rw [←largo v,Nat.add_comm,pow_add]
    gcongr
    norm_num
  omega

theorem paridad (v : Pal) : aporte (false :: v) % 2 = 1 := by
  have : 3^unos v % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [aporte]
  omega

theorem identifica (hl : u.length = v.length) (ho : unos u = unos v)
    (he : aporte u = aporte v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at hl
    | cons c v =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      cases b <;> cases c
      · change unos u = unos v at ho
        rw [aporte,aporte,ho] at he
        rw [ih hl ho (by omega)]
      · have p := paridad u
        rw [he,aporte] at p
        omega
      · have p := paridad v
        rw [← he,aporte] at p
        omega
      · simp only [unos,Nat.succ.injEq] at ho
        simp only [aporte] at he
        rw [ih hl ho (by omega)]

end TramoFinal

#print axioms TramoFinal.aporta_suma
#print axioms TramoFinal.cota
#print axioms TramoFinal.identifica
