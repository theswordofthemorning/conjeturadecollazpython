/- Para el criterio de tres niveles se pueden descartar los errores concentrados. -/
import DecimaMitades
namespace Camaleonas
open Salidas TresUnos TresNiveles Copa

def FilaDePeso (u q : Nat) :=
  (u=654 ∧ q=412) ∨ (u=569 ∧ q=378) ∨ (u=449 ∧ q=330)

set_option exponentiation.threshold 700 in
theorem entropia_fila {u q : Nat} (hf : FilaDePeso u q) :
    2^u*q^q*(u-q)^(u-q) ≤ 2^(9*u/50)*u^u := by
  rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

theorem sin_prefactor {u q D K k x : Nat} (hf : FilaDePeso u q) (he : Insumo D K)
    (hk : (K*2^50).log2<k) (hx : 0<x) (hp : peso (u*k) x=q*k)
    (hd : Cerca D (u*k) x) :
    (2^u*q^q*(u-q)^(u-q))^k ≤ x*(u^u)^k := by
  have hn : NivelDePeso (u*k) (peso (u*k) x) := by
    refine ⟨k,by omega,?_⟩
    rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
  have hc : K*2^50 < 2^k := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) hk)
  have hh : k≤u*k/2 := by
    rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
  have ht := tamano_decima hx hn he
    (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hh)) hd
  have ha : 2^(9*u/50*k) ≤ x := by
    apply (Nat.pow_le_pow_iff_left (n:=30) (by decide)).mp
    apply Nat.le_of_mul_le_mul_left (c:=2^k) _ (Nat.pow_pos (by decide))
    apply Nat.le_trans _ (Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.le_of_lt hc)))
    rw [←Nat.pow_mul,←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
  apply Nat.le_trans (Nat.pow_le_pow_left (entropia_fila hf) k)
  rw [Nat.mul_pow,←Nat.pow_mul]
  exact Nat.mul_le_mul_right _ ha

def Lejos (u q d w k A D : Nat) :=
  ∀ x, x%3≠0 → peso (u*k) x=q*k → ¬ Cerca D (u*k) x → 27*2^(d*k)*A < 3^(w*k)*x

def TresLejos (k A D : Nat) :=
  Lejos 654 412 85 34 k A D ∧ Lejos 569 378 120 48 k A D ∧ Lejos 449 330 200 80 k A D

theorem usar_margen {u q d w k A x : Nat} (hf : FilaDePeso u q)
    (hm : Margen u q d w) (ha : 27*A<2^k)
    (ht : (2^u*q^q*(u-q)^(u-q))^k ≤ x*(u^u)^k) :
    27*2^(d*k)*A < 3^(w*k)*x := by
  have h₁ := Nat.pow_le_pow_left hm k
  rw [Nat.mul_pow (2^(d+1)),←Nat.pow_mul,Nat.add_mul,Nat.one_mul,Nat.pow_add,
    Nat.mul_pow (3^w),←Nat.pow_mul 3] at h₁
  have h₂ := Nat.le_trans h₁ (Nat.mul_le_mul_left _ ht)
  rw [←Nat.mul_assoc (3^(w*k))] at h₂
  have hu : 0<u := by unfold FilaDePeso at hf; omega
  have hb := Nat.le_of_mul_le_mul_right h₂ (Nat.pow_pos (Nat.pow_pos hu))
  have := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (by decide))) hb
  rw [←Nat.mul_assoc,Nat.mul_comm (2^(d*k)) 27] at this
  exact this

theorem completar_fila {u q d w D K k A : Nat} (hf : FilaDePeso u q) (hm : Margen u q d w)
    (he : Insumo D K) (hk : (K*2^50).log2<k) (ha : 27*A<2^k)
    (hl : Lejos u q d w k A D) : Nivel u q d w k A := by
  intro x hx hp
  by_cases hd : Cerca D (u*k) x
  case neg => exact hl x hx hp hd
  have ht := sin_prefactor hf he hk (by omega : 0<x) hp hd
  exact usar_margen hf hm ha ht

theorem suficientes_lejos {D K : Nat} (he : Insumo D K)
    (hl : ∀ A B, ∃ k, B≤k ∧ TresLejos k A D) {x : Nat} (hx : 0<x) : Llega x := by
  apply TresNiveles.suficiente _ hx
  intro A B
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := hl A (B+(K*2^50).log2+(27*A).log2+1)
  have ha : 27*A<2^k := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨m₁,m₂,m₃⟩ := margenes
  exact ⟨k,by omega,completar_fila (by unfold FilaDePeso; omega) m₁ he (by omega) ha h₁,
    completar_fila (by unfold FilaDePeso; omega) m₂ he (by omega) ha h₂,
    completar_fila (by unfold FilaDePeso; omega) m₃ he (by omega) ha h₃⟩

#print axioms entropia_fila
#print axioms sin_prefactor
#print axioms completar_fila
#print axioms suficientes_lejos
end Camaleonas
