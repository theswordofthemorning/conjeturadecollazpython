import CodexBAvocetasConservarElInterior

/- Codex B · R721 · Avocetas. Para un residuo binario fijo la ecuación del encuentro es una recta entera. El módulo del cambio se reduce a la diferencia de pendientes. -/
namespace CodexBAvocetasLaRectaDelEncuentro
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasRestosDeUnaRecta (dif cotas)
open CodexBAvocetasUnaEntradaPorResto (resto)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def coef (n x C p q : ℕ) : ℤ := (C:ℤ)*(2^n*q-3^peso n x*p)
def modulo (n x : ℕ) := (dif n x).natAbs

variable {n x X C p q y w : ℕ}

theorem positivo (l : 0<n) (x : ℕ) : dif n x≠0 := by
  intro h
  have a : 3^peso n x=2^n := by exact_mod_cast (sub_eq_zero.mp h)
  have z := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=peso n x))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤n from l)
  rw [a,pow_add,pow_one] at z
  omega

theorem rango (l : 0<n) (x : ℕ) : 0<modulo n x ∧ modulo n x≤3^n := by
  have u := positivo l x
  have a := cotas n x
  unfold modulo
  have v : ((dif n x).natAbs:ℤ)≤3^n := by
    rw [Int.natCast_natAbs]
    exact abs_le.mpr ⟨a.1,a.2.1⟩
  exact ⟨Int.natAbs_pos.mpr u,by exact_mod_cast v⟩

theorem recta (e : x=y+C*w*p) :
    iterar n x=y+C*w*q ↔
    dif n x*y=coef n x C p q*w-CodexBAvocetasRestosDeUnaRecta.resto n x := by
  rw [←Int.natCast_inj]
  unfold dif coef CodexBAvocetasRestosDeUnaRecta.resto
  have f : (x:ℤ)=y+(C:ℤ)*w*p := by exact_mod_cast e
  push_cast
  constructor
  · intro t
    linear_combination (2:ℤ)^n*t-(3:ℤ)^peso n x*f
  intro t
  apply mul_left_cancel₀ (show (2:ℤ)^n≠0 by positivity)
  linear_combination t+(3:ℤ)^peso n x*f

theorem constantes (e : x%2^n=X%2^n) :
    peso n x=peso n X ∧
    CodexBAvocetasRestosDeUnaRecta.resto n x=CodexBAvocetasRestosDeUnaRecta.resto n X := by
  have fijo (z : ℕ) : CodexBAvocetasRestosDeUnaRecta.resto n z=
      CodexBAvocetasRestosDeUnaRecta.resto n (z%2^n) := by
    unfold CodexBAvocetasRestosDeUnaRecta.resto
    rw [(resto n z).1,(resto n z).2]
    have b : (↑(z%2^n):ℤ)+2^n*↑(z/2^n)=(z:ℤ) := by exact_mod_cast Nat.mod_add_div z (2^n)
    push_cast at b ⊢
    linear_combination (3:ℤ)^peso n (z%2^n)*b
  rw [fijo x,fijo X,(resto n x).2,(resto n X).2,e]
  exact ⟨rfl,rfl⟩

end CodexBAvocetasLaRectaDelEncuentro
#print axioms CodexBAvocetasLaRectaDelEncuentro.positivo
#print axioms CodexBAvocetasLaRectaDelEncuentro.rango
#print axioms CodexBAvocetasLaRectaDelEncuentro.recta
#print axioms CodexBAvocetasLaRectaDelEncuentro.constantes
