/- Testigo compacto. El núcleo verifica las igualdades finales, sin confiar en la inversión. -/
import InicioTernario

namespace CasoRozier
open Salidas TresUnos

theorem impares {k n a : Nat} (h : n+1 = 2^k*a) :
    peso k n = k ∧ iterar k n + 1 = 3^k*a := by
  induction k generalizing n a with
  | zero => simpa [peso,iterar] using h
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    have hi : n % 2 = 1 := by omega
    have ht : T n + 1 = 2^k*(3*a) := by
      rw [Nat.mul_left_comm]
      unfold T
      simp [hi]
      omega
    obtain ⟨hp,he⟩ := ih ht
    rw [peso,iterar,hi,hp,Nat.pow_succ,Nat.mul_assoc,he]
    exact ⟨rfl,rfl⟩

theorem patron {k r a b n : Nat} (ha : n+1 = 2^k*a) (hb : 3^k*a+1 = 2^(r+1)*b) :
    peso (k+(r+1)) n + 1 = k+(r+1) ∧ iterar k n % 2 = 0 ∧ iterar k n + 1 = 3^k*a := by
  obtain ⟨hp,he⟩ := impares ha
  rw [Nat.pow_succ',Nat.mul_assoc] at hb
  have hm : iterar k n % 2 = 0 := by omega
  have ht : T (iterar k n) + 1 = 2^r*b := by
    unfold T
    simp only [hm, ↓reduceIte]
    omega
  rw [InicioTernario.peso_suma,hp,peso,hm,(impares ht).1]
  exact ⟨by omega,rfl,he⟩

def inverso (v : Nat) : Nat → Nat
  | 0 => 1
  | t+1 =>
    let r := inverso v t
    let m := 2^(2^(t+1))
    (r*((2+v*r)%m))%m

def A := inverso (3^31314) 15 % 2^28260
def B := (3^31314*A+1)/2^28260
def N := 2^31314*A-1

set_option exponentiation.threshold 100000
theorem certificado :
    0<N ∧ N<2^59574 ∧ N+1=2^31314*A ∧
    0<B ∧ 3^31314*A+1=2^28260*B ∧
    3*59574^2*(N+1)<2^59575 ∧ 6*31314*28260*A<2^28260 ∧
    10^23437 ≤ 2^28260*B ∧ 2^28260*B < 10^23438 := by
  decide +kernel

theorem posicion :
    peso 59574 N + 1 = 59574 ∧ iterar 31314 N % 2 = 0 ∧ iterar 31314 N + 1 = 3^31314*A :=
  patron (k:=31314) (r:=28259) (n:=N) (a:=A) (b:=B) certificado.2.2.1 certificado.2.2.2.2.1

#print axioms certificado
#print axioms posicion
end CasoRozier
