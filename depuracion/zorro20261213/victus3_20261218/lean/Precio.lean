import Brecha
import IdentidadBase

/-! En un encuentro de dos relojes independientes, un precio estrictamente
mejor garantiza el socio menor. Si el otro inicio ya era pequeño sirve
él mismo. Si se cae antes de la consulta sirve el propio descenso. -/
namespace Precio
open Salidas Reinicios IgualdadIdentitaria QuinceMenos
set_option exponentiation.threshold 9000

def B : Nat := 201326592

theorem inferior (h m : Nat) : 3^peso h m * m ≤ 2^h * iterar h m := by
  induction h generalizing m with
  | zero => simp [peso,iterar]
  | succ h ih =>
    have local1 : 3^(m%2)*m ≤ 2*T m := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one m with a|a <;> rw [a] <;> simp <;> omega
    rw [peso,iterar,Nat.pow_add,Nat.pow_succ]
    calc
      _ = 3^peso h (T m)*(3^(m%2)*m) := by ac_rfl
      _ ≤ 3^peso h (T m)*(2*T m) := Nat.mul_le_mul_left _ local1
      _ = 2*(3^peso h (T m)*T m) := by ac_rfl
      _ ≤ 2*(2^h*iterar h (T m)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by ac_rfl

theorem superior (h n : Nat) (alto : ∀ i, i ≤ h → 67108864 ≤ iterar i n) :
    2^h * B^h * iterar h n ≤ 3^peso h n * (B+1)^h * n := by
  induction h generalizing n with
  | zero => simp [peso,iterar]
  | succ h ih =>
    have mn : 67108864 ≤ n := alto 0 (by omega)
    have local1 : 2 * B * T n ≤ 3^(n%2) * (B+1) * n := by
      unfold T B
      rcases Nat.mod_two_eq_zero_or_one n with a|a <;> rw [a] <;> simp <;> omega
    have p := ih (T n) (fun i hi => alto (i+1) (by omega))
    rw [peso,iterar,Nat.pow_add 3,Nat.pow_succ 2,Nat.pow_succ B,Nat.pow_succ (B+1)]
    calc
      _ = 2*B*(2^h*B^h*iterar h (T n)) := by ac_rfl
      _ ≤ 2*B*(3^peso h (T n)*(B+1)^h*T n) := Nat.mul_le_mul_left _ p
      _ = 3^peso h (T n)*(B+1)^h*(2*B*T n) := by ac_rfl
      _ ≤ 3^peso h (T n)*(B+1)^h*(3^(n%2)*(B+1)*n) := Nat.mul_le_mul_left _ local1
      _ = _ := by ac_rfl

theorem margen {j : Nat} (hj : j≤8192) : 23999*(B+1)^j < 24000*B^j := by
  have c : 23999*(B+1)^8192 < 24000*B^8192 := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_right (a := B^(8192-j))
  calc
    _ ≤ 23999*(B+1)^j*(B+1)^(8192-j) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 23999*(B+1)^8192 := by rw [Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hj]
    _ < 24000*B^8192 := c
    _ = _ := by rw [Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hj]

theorem compara {a b t u : Nat} (hb : 0<b) (r : 24000*a ≤ 23999*b)
    (s : 23999*u < 24000*t) : a*u < b*t := by
  apply Nat.lt_of_mul_lt_mul_left (a:=24000)
  calc
    _ = (24000*a)*u := by ac_rfl
    _ ≤ (23999*b)*u := Nat.mul_le_mul_right _ r
    _ = b*(23999*u) := by ac_rfl
    _ < b*(24000*t) := Nat.mul_lt_mul_of_pos_left s hb
    _ = _ := by ac_rfl

theorem orden {n m j k : Nat} (hn : 67108864≤n)
    (alto : ∀ i, i≤j → n≤iterar i n) (hj : j≤8192) (hk : k≤8192)
    (e : iterar j n=iterar k m)
    (r : 3^peso j n*2^k < 3^peso k m*2^j) : m<n := by
  have inf := inferior k m
  have sup := superior j n (fun i h => Nat.le_trans hn (alto i h))
  have q := Brecha.gap (by omega : j<8917) (by omega : k<8917) r
  have pos : 0<3^peso k m*2^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have p := compara pos q (margen hj)
  apply Nat.lt_of_mul_lt_mul_left (a:=(3^peso k m*2^j)*B^j)
  calc
    _ = (2^j*B^j)*(3^peso k m*m) := by ac_rfl
    _ ≤ (2^j*B^j)*(2^k*iterar k m) := Nat.mul_le_mul_left _ inf
    _ = 2^k*(2^j*B^j*iterar j n) := by rw [e]; ac_rfl
    _ ≤ 2^k*(3^peso j n*(B+1)^j*n) := Nat.mul_le_mul_left _ sup
    _ = (3^peso j n*2^k)*(B+1)^j*n := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right p (by omega)

def Baja (n : Nat) := ∃ m, 0<m ∧ m<n ∧ Identicos n m

theorem positivo {n i : Nat} (hn : 0<n) : 0<iterar i n := by
  have h := inferior i n
  have u := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=peso i n)) hn
  apply Classical.byContradiction
  intro v
  rw [show iterar i n=0 by omega,Nat.mul_zero] at h
  omega

theorem baja {n m j k : Nat} (hn : 67108864≤n) (hm : 0<m)
    (hj : j≤8192) (hk : k≤8192) (e : iterar j n=iterar k m)
    (r : 3^peso j n*2^k < 3^peso k m*2^j) : Baja n := by
  by_cases ha : ∀ i, i≤j → n≤iterar i n
  · exact ⟨m,hm,orden hn ha hj hk e r,encuentro (i:=j) (j:=k) e⟩
  · simp only [Classical.not_forall,Nat.not_le] at ha
    obtain ⟨i,_,hi⟩ := ha
    exact ⟨iterar i n,positivo (by omega),hi,adelante _ _⟩

#print axioms margen
#print axioms orden
#print axioms baja
end Precio
