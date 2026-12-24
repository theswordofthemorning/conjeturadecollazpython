import CodexBAvocetasPlazoDeCualquierCopia

/- Codex B · R697 · Avocetas. Todos los adelantos en un sentido terminan en una misma fecha. Basta almacenar el de menor reloj inicial. -/
namespace CodexBAvocetasUnSaltoPorSentido
open Salidas (iterar sumar)
open CodexBAvocetasCopias (antes)
open CodexBAvocetasCorte (Primero exponente)
open CodexBAvocetasPlazoDeCualquierCopia
attribute [local irreducible] Salidas.T Salidas.iterar

variable {H x y h k i j : ℕ}

theorem fecha (p : Primero H x y) (f : Salto H x y h k) : H≤h+k := by
  by_contra! t
  exact p.2 (h+k) t ⟨0,by omega,h+k,le_rfl,by
    rw [sumar,f.2.2,(CodexBDelCocienteAUnaFilaDeViajeros.dobles ..).1,iterar]⟩

theorem misma (a : 0<x) (p : Primero H x y) (f : Salto H x y h k) (g : Salto H x y i j)
    (u : h≤ i) : h+k=i+j := by
  have t := fecha p f
  have v := g.1
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le u
  have b := g.2.2
  rw [sumar,f.2.2,antes (by omega)] at b
  have z := Nat.eq_of_mul_eq_mul_right a b
  have w := (Nat.pow_right_injective (by decide : 1<2)) z
  omega

theorem comprime (a : 0<x) (p : Primero H x y) (t : ∃ h k, Salto H x y h k) :
    ∃ h<H, ∃ k≤h+Nat.log 2 y, Salto H x y h k ∧
      ∀ r q, Cabe H x y r q ↔ h+max r k≤q := by
  classical
  let h := Nat.find t
  obtain ⟨k,f⟩ := Nat.find_spec t
  refine ⟨h,f.1,k,exponente a le_rfl f.2.2.symm,f,fun r q=>?_⟩
  constructor
  · rintro ⟨i,j,g,b⟩
    have u : h≤ i := Nat.find_min' t ⟨j,g⟩
    have s := misma a p f g u
    omega
  exact fun b=>⟨h,k,f,b⟩

theorem inversa (p : Primero H x y) : Primero H y x :=
  ⟨cambia p.1,fun j v f=>p.2 j v (cambia f)⟩

end CodexBAvocetasUnSaltoPorSentido
#print axioms CodexBAvocetasUnSaltoPorSentido.fecha
#print axioms CodexBAvocetasUnSaltoPorSentido.misma
#print axioms CodexBAvocetasUnSaltoPorSentido.comprime
#print axioms CodexBAvocetasUnSaltoPorSentido.inversa
