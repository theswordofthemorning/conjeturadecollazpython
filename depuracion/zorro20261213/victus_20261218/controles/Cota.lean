/- Lean 4.32.2. Este fichero usa las definiciones del laboratorio.
   El recuento por prefijos de Python da una cota más fina.
   Aquí todas las desigualdades y la criba se comprueban en el núcleo. -/
import BasesPadres
namespace Cota
open Salidas Reinicios QuinceMenos IgualdadIdentitaria

theorem tope (h x : Nat) : peso h x ≤ h := by
  induction h generalizing x with
  | zero => simp [peso]
  | succ h ih =>
    rw [peso]
    have a := ih (T x)
    omega

theorem sumaPeso (a b x : Nat) :
    peso (a+b) x = peso a x + peso b (iterar a x) := by
  induction a generalizing x with
  | zero => simp [peso,iterar]
  | succ a ih => rw [Nat.succ_add, peso, ih, peso, iterar, Nat.add_assoc]

theorem techo {h x : Nat} (hx : ∀ i ≤ h, 4096 ≤ iterar i x) :
    2^h * 4096^(peso h x) * iterar h x ≤ 12289^(peso h x) * x := by
  induction h generalizing x with
  | zero => simp [peso,iterar]
  | succ h ih =>
    have pl : 4096 ≤ x := hx 0 (Nat.zero_le _)
    have un : 2 * 4096^(x%2) * T x ≤ 12289^(x%2) * x := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one x with he|he <;> rw [he] <;> simp <;> omega
    have prev := ih (x:=T x) (fun i hi => hx (i+1) (Nat.succ_le_succ hi))
    rw [peso, iterar, Nat.pow_succ, Nat.pow_add, Nat.pow_add]
    calc
      _ = (2*4096^(x%2)) * (2^h*4096^(peso h (T x))*iterar h (T x)) := by ac_rfl
      _ ≤ (2*4096^(x%2)) * (12289^(peso h (T x))*T x) := Nat.mul_le_mul_left _ prev
      _ = 12289^(peso h (T x)) * (2*4096^(x%2)*T x) := by ac_rfl
      _ ≤ 12289^(peso h (T x)) * (12289^(x%2)*x) := Nat.mul_le_mul_left _ un
      _ = _ := by ac_rfl

theorem obligado {h x k : Nat} (hx : 4096 ≤ x) (hno : ∀ i ≤ h, x ≤ iterar i x)
    (sep : 12289^k < 2^h*4096^k) : k < peso h x := by
  have h1 := techo (h:=h) (x:=x) fun i hi => Nat.le_trans hx (hno i hi)
  have h2 := Nat.le_trans (Nat.mul_le_mul_left _ (hno h (Nat.le_refl _))) h1
  have h3 := Nat.le_of_mul_le_mul_right h2 (by omega : 0<x)
  apply Nat.lt_of_not_le
  intro he
  have q := Nat.mul_le_mul h3 (Nat.pow_le_pow_left (by decide : 4096≤12289) (k-peso h x))
  rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le he] at q
  exact (Nat.not_le_of_lt sep) q

def suma : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => suma n f + f n

theorem separar (n : Nat) (f : Nat → Nat) :
    suma (2*n) f = suma n (fun i => f (2*i)) + suma n (fun i => f (2*i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, suma, suma, ih, suma, suma]
    omega

theorem lineal (n k : Nat) (f : Nat → Nat) :
    suma n (fun i => k*f i) = k*suma n f := by
  induction n with
  | zero => simp [suma]
  | succ n ih => rw [suma, ih, suma, Nat.mul_add]

def precio (h x : Nat) := 5^(peso h x) * 3^(h-peso h x)
def factor (x : Nat) := if x%2=0 then 3 else 5

theorem avance (h x : Nat) : precio (h+1) x = factor x * precio h (T x) := by
  have hw := tope h (T x)
  unfold precio factor
  rw [peso]
  rcases Nat.mod_two_eq_zero_or_one x with he|he
  · rw [he,Nat.zero_add, if_pos rfl, show h+1-peso h (T x) = (h-peso h (T x))+1 by omega,
      Nat.pow_succ]
    ac_rfl
  · rw [he, if_neg (by decide : ¬(1:Nat)=0), Nat.pow_add, Nat.pow_one,
        show h+1-(1+peso h (T x)) = h-peso h (T x) by omega]
    ac_rfl

theorem mitad (h x a : Nat) :
    (fun i => precio (h+1) (x+a*(2*i))) =
      (fun i => factor x * precio h (T x + (3^(x%2)*a)*i)) := by
  funext i
  rw [avance, show x+a*(2*i) = x+2^(0+1)*(a*i) by
        rw [show 2^(0+1)=2 by decide, Nat.mul_left_comm a 2]]
  have e := bit x 0 (a*i)
  unfold factor
  rw [e.1,e.2,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]

theorem impar (a w : Nat) (ha : a%2=1) : (3^w*a)%2=1 := by
  rw [Nat.mul_mod, Nat.pow_mod, ha]
  simp

theorem total (h x a : Nat) (ha : a%2=1) :
    suma (2^h) (fun i => precio h (x+a*i)) = 8^h := by
  induction h generalizing x a with
  | zero => simp [precio,peso,suma]
  | succ h ih =>
    have fg : factor x + factor (x+a) = 8 := by unfold factor; split <;> split <;> omega
    have e : (fun i => precio (h+1) (x+a*(2*i+1))) =
        (fun i => precio (h+1) (x+a+a*(2*i))) := by
      funext i
      rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm x a, Nat.add_assoc]
    rw [Nat.pow_succ', separar, e, mitad h x a, mitad h (x+a) a,
        lineal, lineal, ih _ _ (impar _ _ ha), ih _ _ (impar _ _ ha),
        ← Nat.add_mul, fg, Nat.pow_succ']

theorem recaudo (n : Nat) (P : Nat → Bool) (f : Nat → Nat) (k : Nat)
    (hp : ∀ t, P t = true → k ≤ f t) :
    ((List.range n).filter P).length*k ≤ suma n f := by
  induction n with
  | zero => simp [suma]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Nat.add_mul, suma]
    refine Nat.add_le_add ih ?_
    cases h : P n with
    | true => simpa [h] using hp n h
    | false => simp [h]

theorem minimo {h k x : Nat} (hk : k ≤ peso h x) :
    5^k*3^(h-k) ≤ precio h x := by
  have hw := tope h x
  unfold precio
  have e := Nat.pow_le_pow_left (by decide : 3 ≤ 5) (peso h x-k)
  calc
    _ = (5^k*3^(peso h x-k))*3^(h-peso h x) := by
      rw [Nat.mul_assoc, ←Nat.pow_add, show peso h x-k+(h-peso h x)=h-k by omega]
    _ ≤ (5^k*5^(peso h x-k))*3^(h-peso h x) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)
    _ = _ := by rw [←Nat.pow_add, Nat.add_sub_of_le hk]

def conserva (h k x a t : Nat) : Bool := decide (k ≤ peso h (x+a*t))

theorem cuenta {h x a k d : Nat} (ha : a%2=1)
    (sep : d*8^h < 2^h*(5^k*3^(h-k))) :
    d * ((List.range (2^h)).filter (conserva h k x a)).length < 2^h := by
  have b := recaudo (2^h) (conserva h k x a) (fun t => precio h (x+a*t))
    (5^k*3^(h-k)) fun t ht => minimo (of_decide_eq_true ht)
  rw [total h x a ha] at b
  have e := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d b) sep
  rw [← Nat.mul_assoc] at e
  exact Nat.lt_of_mul_lt_mul_right e

#print axioms obligado
#print axioms total
#print axioms cuenta
end Cota

namespace Cota
open Salidas Reinicios QuinceMenos IgualdadIdentitaria

def inicio (r t : Nat) := r+589824*t
def x0 (r : Nat) := iterar 16 r
def salto (r : Nat) := 3^(peso 16 r)*9

theorem prefijo (r t : Nat) :
    iterar 16 (inicio r t) = x0 r+salto r*t ∧ peso 16 (inicio r t)=peso 16 r := by
  have h := alzar 16 r (9*t)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h
  exact h

theorem residuo (h x a t : Nat) :
    peso h (x+a*t) = peso h (x+a*(t%2^h)) := by
  have e : x+a*t = (x+a*(t%2^h))+2^h*(a*(t/2^h)) := by
    rw [Nat.add_assoc, Nat.mul_left_comm (2^h) a, ←Nat.mul_add,Nat.mod_add_div]
  exact (congrArg (peso h) e).trans (alzar h _ _).2

theorem acotada {r h k t : Nat} (hr : r ∈ pendientes) (hh : 167 ≤ 16+h)
    (s : 12289^(k+15) < 2^(16+h)*4096^(k+15))
    (hn : ∀ i ≤ 16+h, inicio r t ≤ iterar i (inicio r t)) :
    conserva h k (x0 r) (salto r) (t%2^h) = true := by
  have grande : 4096 ≤ inicio r t := by
    by_cases ht : t=0
    · obtain ⟨i,hi,hb,_⟩ := BasesPadres.rama hr
      have he := hn i (Nat.le_trans hi hh)
      rw [ht] at he
      simp [inicio] at he
      exact (Nat.not_le_of_lt hb he).elim
    · unfold inicio
      omega
  have e := obligado grande hn s
  rw [sumaPeso, (prefijo r t).1, (prefijo r t).2, residuo h] at e
  have w := tope 16 r
  apply decide_eq_true
  omega

theorem imparSalto (r : Nat) : salto r % 2=1 := impar 9 _ (by decide)

def criba (r : Nat) := conserva 8176 5153 (x0 r) (salto r)

set_option exponentiation.threshold 9000 in
theorem desigualdad : 12289^(5153+15) < 2^(16+8176)*4096^(5153+15) := by decide +kernel

set_option exponentiation.threshold 9000 in
theorem precioFinal : 10^121*8^8176 < 2^8176*(5^5153*3^(8176-5153)) := by decide +kernel

set_option exponentiation.threshold 9000

theorem porcentaje (r : Nat) :
    10^121 * ((List.range (2^8176)).filter (criba r)).length < 2^8176 :=
  cuenta (x:=x0 r) (imparSalto r) precioFinal

theorem cae {r t : Nat} (hr : r ∈ pendientes) (h : criba r (t%2^8176) = false) :
    ∃ j, j ≤ 8192 ∧ iterar j (inicio r t) < inicio r t := by
  apply Classical.byContradiction
  intro hf
  have hn : ∀ i ≤ 16+8176, inicio r t ≤ iterar i (inicio r t) := by
    intro i hi
    exact Nat.not_lt.mp fun hi' => hf ⟨i,hi,hi'⟩
  have hh := acotada hr (by decide : 167 ≤ 16+8176) desigualdad hn
  exact Bool.false_ne_true (h.symm.trans hh)

theorem reduce :
    Collatz ↔ ∀ r ∈ pendientes, ∀ t, criba r (t%2^8176) = true →
      ∃ m, 1 ≤ m ∧ m < inicio r t ∧ Identicos (inicio r t) m := by
  constructor
  · intro hc r hr t _
    have e := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp BasesPadres.finito r hr)).1
    exact (ley_iff_collatz.mpr hc) _ (by unfold inicio; omega)
  · intro h
    apply reduccion.mpr
    intro n hn hr
    let r := n%MF
    let t := n/MF
    have e : n=inicio r t := (Nat.mod_add_div n MF).symm
    rw [e] at hn ⊢
    cases hh : criba r (t%2^8176) with
    | true => exact h r hr t hh
    | false =>
      obtain ⟨i,_,hi⟩ := cae hr hh
      exact ⟨_,BasesPadres.positivo i _ (by omega),hi,adelante i _⟩

#print axioms desigualdad
#print axioms precioFinal
#print axioms porcentaje
#print axioms cae
#print axioms reduce
end Cota
