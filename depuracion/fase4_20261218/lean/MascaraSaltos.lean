/- Extracción paralela de las posiciones a*i de una tabla de bits.
   Sólo se usan los lemas de testBit del núcleo. -/
namespace MascaraSaltos

def banda (ancho paso : Nat) : Nat → Nat
  | 0 => (1 <<< ancho)-1
  | n+1 =>
    let b:=banda ancho paso n
    b ||| (b <<< (paso*2^n))

theorem banda_lee {l s : Nat} (hl : l≤s) (n r j : Nat) (hj : j<s) :
    (banda l s n).testBit (s*r+j) = true ↔ r<2^n ∧ j<l := by
  induction n generalizing r with
  | zero =>
    rw [banda,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    by_cases hr : r=0
    · simp [hr]
    · have h : s≤s*r := by
        simpa using Nat.mul_le_mul_left s (show 1≤r by omega)
      simp [show ¬r<1 by omega, show ¬s*r+j<l by omega]
  | succ n ih =>
    rw [banda,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,ih,Nat.pow_succ]
    by_cases h : r<2^n
    · have d : s*(r+1) ≤ s*2^n := Nat.mul_le_mul_left s h
      rw [Nat.mul_add,Nat.mul_one] at d
      omega
    · obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show 2^n≤r by omega)
      have d : s*r+j = s*2^n+(s*q+j) := by rw [hq,Nat.mul_add,Nat.add_assoc]
      rw [d,Nat.add_sub_cancel_left,ih]
      omega

def compactar (a : Nat) : Nat → Nat → Nat → Nat
  | 0,_,x => x
  | n+1,l,x =>
    let y := (x ||| (x >>> ((a-1)*l))) &&& banda (2*l) (a*(2*l)) n
    compactar a n (2*l) y

def Bloques (a n l x z : Nat) : Prop :=
  ∀ i < 2^n, ∀ j < a*l, x.testBit (a*l*i+j) = true ↔
    j<l ∧ z.testBit (a*(l*i+j)) = true

theorem juntar {a n l x z : Nat} (ha : 2≤a) (hl : 0<l)
    (h : Bloques a (n+1) l x z) :
    Bloques a n (2*l) ((x ||| (x >>> ((a-1)*l))) &&& banda (2*l) (a*(2*l)) n) z := by
  intro i hi j hj
  have h2 : 2*l≤a*l := Nat.mul_le_mul_right l ha
  have h3 : 2*l≤a*(2*l) := by rw [Nat.mul_left_comm a 2]; omega
  have g : (a-1)*l=a*l-l := by rw [Nat.sub_mul,Nat.one_mul]
  rw [Nat.testBit_and,Bool.and_eq_true,banda_lee h3 n i j hj, Nat.testBit_or,
    Nat.testBit_shiftRight,Bool.or_eq_true]
  by_cases u : j<2*l
  · have he : a*(2*l)*i=a*l*(2*i) := by rw [Nat.mul_comm 2 l,←Nat.mul_assoc,Nat.mul_assoc]
    have f : 2*l*i=l*(2*i) := by rw [Nat.mul_comm 2 l,Nat.mul_assoc]
    have e : 2*i+1 < 2^(n+1) := by rw [Nat.pow_succ]; omega
    rw [he,h (2*i) (by omega) j (by omega),f]
    by_cases b : j<l
    · rw [show (a-1)*l+(a*l*(2*i)+j)=a*l*(2*i)+((a-1)*l+j) by omega,
          h (2*i) (by omega) _ (by omega)]
      simp [b,hi,u,show ¬(a-1)*l+j<l by omega]
    · have eq : (a-1)*l+(a*l*(2*i)+j) = a*l*(2*i+1)+(j-l) := by
        rw [Nat.mul_add,Nat.mul_one]; omega
      have eq' : l*(2*i+1)+(j-l)=l*(2*i)+j := by rw [Nat.mul_add,Nat.mul_one]; omega
      rw [eq,h (2*i+1) e _ (by omega),eq']
      simp [b,hi,u,show j-l<l by omega]
  · simp [u]

theorem contraer {a n l x z : Nat} (ha : 2≤a) (hl : 0<l)
    (h : Bloques a n l x z) (j : Nat) (hj : j<l*2^n) :
    (compactar a n l x).testBit j = z.testBit (a*j) := by
  induction n generalizing x l with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at hj
    have m : 2*l≤a*l := Nat.mul_le_mul_right l ha
    have b:=h 0 (by decide) j (by omega)
    simp [hj] at b
    simpa only [compactar] using b
  | succ n ih =>
    rw [Nat.pow_succ',←Nat.mul_assoc,Nat.mul_comm l 2] at hj
    exact ih (by omega) (juntar ha hl h) hj

def extraer (a n z : Nat) :=
  if a==1 then z else compactar a n 1 (z &&& banda 1 a n)

theorem extraer_lee {a n z j : Nat} (ha : 1≤a) (hj : j<2^n) :
    (extraer a n z).testBit j = z.testBit (a*j) := by
  by_cases h : a=1
  · simp [h,extraer]
  simp only [extraer,beq_iff_eq,h,ite_false]
  refine contraer (by omega) (by decide) ?_ j (by simpa using hj)
  intro i hi u hu
  simp only [Nat.mul_one,Nat.one_mul] at *
  rw [Nat.testBit_and,Bool.and_eq_true,banda_lee ha n i u hu]
  by_cases b : u<1
  · simp [show u=0 by omega,hi]
  · simp [b]

#print axioms extraer_lee
end MascaraSaltos
