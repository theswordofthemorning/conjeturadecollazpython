/- Corte autónomo de la prueba del laboratorio. Lean 4.32.2.
   Generado por generar_certificado_rozier.py. No requiere Mathlib ni abc.
   CotaUno es LBH con q=j-1 y C=1 después de eliminar denominadores. -/

namespace Salidas
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2
def iterar : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => iterar n (T x)
end Salidas

namespace TresUnos
open Salidas
def peso : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => peso k (T x) + x % 2
end TresUnos

namespace InicioTernario
open Salidas TresUnos
theorem peso_suma (i j x : Nat) :
    peso (i+j) x = peso i x + peso j (iterar i x) := by
  induction i generalizing x with
  | zero => simp [peso, iterar]
  | succ i ih =>
    rw [Nat.succ_add, peso, peso, iterar, ih]
    omega
end InicioTernario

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
end CasoRozier

namespace ContraejemploRozier
open Salidas TresUnos CasoRozier

/-- Forma entera de LBH con C=1 y q=j−1. -/
def CotaUno (j n : Nat) := 2^j*(j-1)^(j-1) ≤ n*j*j^j

def A₀ := inverso (3^500108) 18 % 2^143813
def B₀ := (3^500108*A₀+1)/2^143813
def N₀ := 2^500108*A₀-1

set_option exponentiation.threshold 1000000

theorem datos :
    0<N₀ ∧ N₀<2^643918 ∧ N₀+1=2^500108*A₀ ∧
    0<B₀ ∧ 3^500108*A₀+1=2^143813*B₀ ∧
    6*500108*143813*A₀<2^143813 ∧
    10^281891 ≤ 2^143813*B₀ ∧ 2^143813*B₀ < 10^281892 := by
  decide +kernel

theorem fallan : ¬ CotaUno 643918 N₀ ∧ ¬ CotaUno 643921 N₀ := by
  unfold CotaUno
  decide +kernel

/-- Certificado racional para el exponente mínimo de este origen. -/
theorem margen :
    77659337*(2^643921*643920^643920) < 1000000000*(N₀*643921*643921^643921) ∧
    1000000000*(N₀*643921*643921^643921) < 77659339*(2^643921*643920^643920) ∧
    643921^19105*77659339^100000 < 1000000000^100000 ∧
    1000000000^100000 < 643921^19106*77659337^100000 := by
  decide +kernel

theorem testigo {k a b r n : Nat} (ha : n+1=2^k*a) (hb : 3^k*a+1=2^(r+1)*b)
    (hn : 0<n) (ht : n < 2^(k+(r+1))) (hf : ¬ CotaUno (k+(r+1)) n) :
    0<n ∧ n<2^(k+(r+1)) ∧ peso (k+(r+1)) n+1=k+(r+1) ∧
    iterar k n%2=0 ∧ ¬ CotaUno (k+(r+1)) n := by
  obtain ⟨hp,he,_⟩ := patron ha hb
  exact ⟨hn,ht,hp,he,hf⟩

theorem falso :
    ¬ (∀ j n : Nat, 2 ≤ j → 0<n → n<2^j → peso j n+1=j → CotaUno j n) := by
  intro h
  have hu := datos
  have hv : N₀ < 2^(500108+(143812+1)) :=
    Nat.lt_of_lt_of_le hu.2.1 (Nat.pow_le_pow_right (by decide) (by decide))
  have hx := testigo (n:=N₀) (k:=500108) (r:=143812) (a:=A₀) (b:=B₀)
    hu.2.2.1 hu.2.2.2.2.1 hu.1 hv fallan.2
  exact hx.2.2.2.2 (h _ _ (by decide) hx.1 hx.2.1 hx.2.2.1)

theorem anterior :
    ∃ n, 0<n ∧ n<2^643918 ∧ peso 643918 n+1=643918 ∧
      iterar 500108 n%2=0 ∧ ¬ CotaUno 643918 n := by
  have hb : 3^500108*A₀+1=2^(143809+1)*(8*B₀) := by
    rw [datos.2.2.2.2.1, ← Nat.mul_assoc]
  exact ⟨N₀, testigo (n:=N₀) (k:=500108) (r:=143809) (a:=A₀) (b:=8*B₀)
    datos.2.2.1 hb datos.1 datos.2.1 fallan.1⟩

#print axioms margen
#print axioms anterior
#print axioms datos
#print axioms fallan
#print axioms falso
end ContraejemploRozier
