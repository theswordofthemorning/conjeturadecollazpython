/- Todos los índices con 19 impares a partir del quinto sitio. -/
import InicioTernario
namespace DiferenciaTrece
open Salidas TresUnos UnPasoMas MapaFamilias

theorem indice {p q k k₀ : Nat} (hq : Nat.Coprime (2^19) q)
    (ha : 2^19 ∣ p+q*k+1) (hb : 2^19 ∣ p+q*k₀+1) (hk : k₀ < 2^19) :
    ∃ t, k=k₀+2^19*t := by
  have paso : ∀ i j, 2^19 ∣ p+q*i+1 → 2^19 ∣ p+q*j+1 → 2^19 ∣ i-j := by
    intro i j hi hj
    apply hq.dvd_of_dvd_mul_left
    rw [Nat.mul_sub_left_distrib]
    have := Nat.dvd_sub hi hj
    rwa [Nat.add_sub_add_right,Nat.add_sub_add_left] at this
  have := Nat.eq_zero_of_dvd_of_lt (paso _ _ hb ha) (by omega)
  obtain ⟨t,ht⟩ := paso _ _ ha hb
  exact ⟨t,by omega⟩

def Regla (r : Nat) : Prop :=
  ∀ k n, iterar 5 (familia r k)+1=2^19*n →
    ∃ l h, l<k ∧ h≤19 ∧ iterar 24 (familia r k)+1=3^19*n ∧
      iterar (5+h) (familia r l)+1=3^6*n

theorem testigo (r p q k₀ l₀ n₀ h m d : Nat)
    (hc : iterar 5 r=p ∧ 3^(peso 5 r+1)=q)
    (ha : p+q*k₀+1=2^19*n₀ ∧ p+q*l₀+m=2^h*(3^d*n₀))
    (hb : l₀<k₀ ∧ k₀<2^19 ∧ h≤19 ∧ 2^h*3^d≤2^19 ∧ 0<m)
    (hf : PuenteFases.referencia h m=1 ∧ PuenteFases.peso h m+d=6) :
    Regla r := by
  intro k n hk
  have hq : Nat.Coprime (2^19) q := by
    rw [← hc.2]
    exact ((show Nat.Coprime 2 3 by decide).pow_left 19).pow_right _
  have hp : ∀ i, iterar 5 (familia r i)=p+q*i := by
    intro i
    rw [cinco,hc.1,hc.2]
  obtain ⟨hl,hk₀,hh,hd,hm⟩ := hb
  have h1 := racha hk
  rw [hp] at hk
  obtain ⟨t,ht⟩ := indice hq ⟨n,hk⟩ ⟨n₀,ha.1⟩ hk₀
  have hn : n=n₀+q*t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^19 by decide)
    rw [← hk,ht,Nat.mul_add,Nat.mul_left_comm q,Nat.mul_add,← ha.1]
    omega
  let l := l₀+2^h*3^d*t
  have h2 : iterar 5 (familia r l)+m=2^h*(3^d*n) := by
    rw [hp,hn]
    unfold l
    have := ha.2
    grind
  have h3 := PuenteFases.traslado h _ _ _ hm h2
  rw [hf.1,← Nat.mul_assoc,← Nat.pow_add,hf.2] at h3
  have := Nat.mul_le_mul_right t hd
  refine ⟨l,h,by unfold l; omega,hh,?_,?_⟩
  · rw [show 24=5+19 by decide,sumar]
    exact h1
  · rw [sumar]
    exact h3

#print axioms testigo
end DiferenciaTrece
