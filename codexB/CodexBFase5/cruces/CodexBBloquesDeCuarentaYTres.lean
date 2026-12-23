import CodexBCorteObligado

/- Codex B · Cuenta de los residuos que evitan una palabra
   en todos los bloques disjuntos de 43 posiciones. -/
namespace CodexBBloquesDeCuarentaYTres
open Finset
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBCorteObligado (evita L u datos baja)
attribute [local irreducible] Salidas.T iterar peso
variable {x y d n : ℕ}

theorem recupera (a : x%L=d) (b : y%L=d)
    (e : iterar 43 x ≡ iterar 43 y [MOD L^n]) : x ≡ y [MOD L^(n+1)] := by
  have v := Nat.mod_add_div x L
  have w := Nat.mod_add_div y L
  rw [a] at v
  rw [b] at w
  have p (z : ℕ) : iterar 43 (d+L*z)=iterar 43 d+3^peso 43 d*z := (alzar 43 d z).1
  rw [←v,←w,p,p] at e
  have c : Nat.Coprime (L^n) (3^peso 43 d) := by
    unfold L
    exact (((show Nat.Coprime 2 3 by decide).pow_left _).pow_left _).pow_right _
  have t := Nat.ModEq.cancel_left_of_coprime c (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) e)
  rw [pow_succ',←v,←w]
  exact (Nat.ModEq.mul_left' L t).add_left d

theorem residuos (n : ℕ) (s : Finset ℕ) (f : ℕ → ℕ)
    (p : ∀ x∈s, evita (f x) n)
    (a : ∀ x∈s, ∀ y∈s, f x ≡ f y [MOD L^n] → x=y) :
    #s≤(L-1)^n := by
  induction n generalizing f s with
  | zero =>
    rw [pow_zero]
    exact Finset.card_le_one.mpr (fun x h y g=>a x h y g (by simp [Nat.ModEq,Nat.mod_one]))
  | succ n ih =>
    let t := (range L).erase u
    have l : #t=L-1 := by
      rw [show t=(range L).erase u by rfl,card_erase_of_mem (mem_range.mpr datos.2.2.1),card_range]
    rw [pow_succ,←l]
    apply Finset.card_le_mul_card_image_of_maps_to (f:=fun x=>f x%L)
    · intro x h
      exact mem_erase.mpr ⟨(baja.mp (p _ h)).1,mem_range.mpr (Nat.mod_lt _ (by decide : 0<L))⟩
    intro d _
    rw [l]
    apply ih _ (fun x=>iterar 43 (f x))
    · intro x h
      exact (baja.mp (p x (mem_filter.mp h).1)).2
    intro x hx y hy e
    obtain ⟨m,g⟩ := mem_filter.mp hx
    obtain ⟨k,q⟩ := mem_filter.mp hy
    exact a x m y k (recupera g q e)

end CodexBBloquesDeCuarentaYTres
#print axioms CodexBBloquesDeCuarentaYTres.recupera
#print axioms CodexBBloquesDeCuarentaYTres.residuos
