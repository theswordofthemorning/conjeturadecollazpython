import Precio

/-! Precios de ambos lados cuando se determina cuál de los dos
pasará por la trayectoria del centro. Se trabaja en el atajo T. -/
namespace PrecioLateral
open Salidas Reinicios QuinceMenos Precio
set_option exponentiation.threshold 9000
set_option maxHeartbeats 12000000

variable {x s n m j k b w v a : Nat}

/-- 0 para izquierda, 1 para derecha. -/
def lado (x s : Nat) := if s=0 then x/3 else 3*x+x%3

inductive Elige : Nat → Nat → Prop
  | decide (x : Nat) (h : x%3=1) : Elige x (x%2)
  | sigue (x s : Nat) (h : x%3=2) (e : Elige (T x) s) : Elige x s

theorem indice (e : Elige x s) : s≤1 := by
  induction e with
  | decide => omega
  | sigue _ _ _ _ ih => exact ih

theorem espera (h : x%3=2) (s : Nat) : T (lado x s)=lado (T x) s := by
  by_cases a : s=0
  · unfold lado
    rw [if_pos a,if_pos a]
    unfold T
    split <;> split <;> omega
  unfold lado
  rw [if_neg a,if_neg a]
  unfold T
  split <;> split <;> omega

theorem elige (hx : x%3≠0) : ∃ s, Elige x s := by
  suffices ∀ d y, y%3≠0 → ¬2^d ∣ y+1 → ∃ s, Elige y s by
    apply this (x+1) x hx
    intro h
    exact Nat.not_lt_of_le (Nat.le_of_dvd (by omega) h) Nat.lt_two_pow_self
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    intro y u b
    by_cases p : y%3=1
    · exact ⟨_,Elige.decide y p⟩
    have a : y%3=2 := by omega
    by_cases c : y%2=0
    · exact ⟨_,Elige.sigue y _ a (Elige.decide (T y) (by unfold T; rw [if_pos c]; omega))⟩
    have t : T y%3≠0 := by unfold T; rw [if_neg c]; omega
    have v : ¬2^d ∣ T y+1 := by
      intro r
      apply b
      apply (Nat.Coprime.pow_left (d+1) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
      rw [show 3*(y+1)=2*(T y+1) by unfold T; rw [if_neg c]; omega,Nat.pow_succ',
          Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
      exact r
    obtain ⟨s,g⟩ := ih (T y) t v
    exact ⟨s,Elige.sigue y _ a g⟩

theorem unico (e : Elige x s) (f : Elige x b) : s=b := by
  induction e with
  | decide => cases f <;> omega
  | sigue _ _ _ _ ih =>
    cases f with
    | decide => omega
    | sigue _ _ _ g => exact ih g

theorem alcanza (e : Elige x s) : ∃ i, iterar i x=iterar i (lado x s) := by
  induction e with
  | decide x h =>
    refine ⟨1,?_⟩
    change T x=T (lado x (x%2))
    by_cases c : x%2=0
    · rw [lado,if_pos c]
      unfold T
      split <;> split <;> omega
    rw [lado,if_neg c]
    unfold T
    split <;> split <;> omega
  | sigue x s h _ ih =>
    obtain ⟨i,f⟩ := ih
    exact ⟨i+1,by rw [iterar,iterar,espera h,f]⟩

end PrecioLateral
#print axioms PrecioLateral.elige
#print axioms PrecioLateral.unico
#print axioms PrecioLateral.alcanza

namespace PrecioLateral
open Salidas Reinicios QuinceMenos Precio
set_option exponentiation.threshold 9000
set_option maxHeartbeats 24000000

variable {n m j k s : Nat}

theorem margen_dos (hj : j≤8192) : 23999*(B+1)^(j+2) < 24000*B^(j+2) := by
  have c : 23999*(B+1)^8194 < 24000*B^8194 := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_right (a:=B^(8194-(j+2)))
  calc
    _ ≤ 23999*(B+1)^(j+2)*(B+1)^(8194-(j+2)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 23999*(B+1)^8194 := by rw [Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (by omega)]
    _ < 24000*B^8194 := c
    _ = _ := by rw [Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (by omega)]

def iz (s : Nat) := if s=0 then 1 else 0
def de (s : Nat) := if s=0 then 0 else 1

theorem correccion {x : Nat} (hx : 67108864≤x) (s : Nat) :
    3^iz s*lado x s*B^2 ≤ 3^de s*x*(B+1)^2 := by
  unfold iz de lado B
  split <;> omega

theorem orden (hn : 67108864≤n) (alto : ∀ i, i≤j → n≤iterar i n)
    (hj : j≤8192) (hk : k≤8192) (e : iterar k m=lado (iterar j n) s)
    (p : 3^(peso j n+de s)*2^k < 3^(peso k m+iz s)*2^j) :
    m<n := by
  have a := Precio.inferior k m
  have b := Precio.superior j n (fun i h => Nat.le_trans hn (alto i h))
  have r := correccion (Nat.le_trans hn (alto j (Nat.le_refl _))) s
  have q := Brecha.gap (by omega : j<8917) (by omega : k<8917) p
  have t := compara (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) q
    (margen_dos hj)
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(peso k m+iz s)*2^j*B^(j+2))
  calc
    _ = (3^iz s*2^j*B^(j+2))*(3^peso k m*m) := by rw [Nat.pow_add 3]; ac_rfl
    _ ≤ (3^iz s*2^j*B^(j+2))*(2^k*iterar k m) := Nat.mul_le_mul_left _ a
    _ = (2^j*B^j*2^k)*(3^iz s*lado (iterar j n) s*B^2) := by
          rw [e,Nat.pow_add B]; ac_rfl
    _ ≤ (2^j*B^j*2^k)*(3^de s*iterar j n*(B+1)^2) := Nat.mul_le_mul_left _ r
    _ = (3^de s*2^k*(B+1)^2)*(2^j*B^j*iterar j n) := by ac_rfl
    _ ≤ (3^de s*2^k*(B+1)^2)*(3^peso j n*(B+1)^j*n) := Nat.mul_le_mul_left _ b
    _ = 3^(peso j n+de s)*2^k*(B+1)^(j+2)*n := by
          rw [Nat.pow_add 3,Nat.pow_add (B+1)]; ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right t (by omega)

theorem baja (hn : 67108864≤n) (hm : 0<m) (hj : j≤8192) (hk : k≤8192)
    (esc : Elige (iterar j n) s) (e : iterar k m=lado (iterar j n) s)
    (p : 3^(peso j n+de s)*2^k < 3^(peso k m+iz s)*2^j) :
    Baja n := by
  by_cases ha : ∀ i, i≤j → n≤iterar i n
  · obtain ⟨l,h⟩ := alcanza esc
    exact ⟨m,hm,orden hn ha hj hk e p,
      encuentro (i:=j+l) (j:=k+l) (by rw [sumar,sumar,e,h])⟩
  simp only [Classical.not_forall,Nat.not_le] at ha
  obtain ⟨i,_,hi⟩ := ha
  exact ⟨iterar i n,positivo (by omega),hi,adelante _ _⟩

end PrecioLateral
#print axioms PrecioLateral.margen_dos
#print axioms PrecioLateral.orden
#print axioms PrecioLateral.baja
