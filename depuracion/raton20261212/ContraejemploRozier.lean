/- Contraejemplo a la especialización C=1 de LBH, con un único término par. -/
import CasoRozier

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
