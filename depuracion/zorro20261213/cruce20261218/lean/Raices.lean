import Prefijos
import Cota

/-!
  Ratón y Leonas. Filtro necesario sobre el origen mínimo de una clase.
  Los j pasos son los de T, después de la fecha cero y también después de 1.
  La etiqueta de la clase, en cambio, usa encuentros del mapa clásico.
-/
namespace Raices
open Finset IgualdadIdentitaria QuinceMenos Reinicios Salidas Prefijos

def Minimo (x : ℕ) : Prop :=
  0 < x ∧ ∀ y, 0 < y → Identicos x y → x ≤ y

theorem existe {x : ℕ} (hx : 0 < x) :
    ∃ m, Minimo m ∧ Identicos x m ∧ m ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : Minimo x
    · exact ⟨x,h,identicos_refl _,le_rfl⟩
    have e : ∃ y, 0 < y ∧ Identicos x y ∧ y < x := by
      by_contra! f
      exact h ⟨hx,fun y hy hi => f y hy hi⟩
    obtain ⟨y,hy,hi,hl⟩ := e
    obtain ⟨m,hm,he,hm'⟩ := ih y hl hy
    exact ⟨m,hm,identicos_trans hi he,hm'.trans hl.le⟩

theorem obligado {m : ℕ} (hm : Minimo m) (h : 1 < m) :
    MF ≤ m ∧ m % MF ∈ pendientes := by
  constructor
  · by_contra! hl
    have he := (llega_a_1_iff m).mp (BasesPadres.intervalo m hm.1 hl)
    exact (hm.2 1 (by decide) he).not_gt h
  · by_contra hn
    obtain ⟨y,hy,hl,he⟩ := salvo_pendientes m h hn
    exact (hm.2 _ hy he).not_gt hl

theorem separacion : 12289^94 < 2^149 * 4096^94 := by decide +kernel

theorem pendiente {m : ℕ} (hm : Minimo m) (h : 1 < m) {i : ℕ} (hi : 0 < i) :
    94*i < 149*peso i m := by
  have hno (j : ℕ) (_ : j ≤ i) : m ≤ iterar j m :=
    hm.2 _ (BasesPadres.positivo _ _ hm.1) (adelante _ _)
  have hl : 4096 ≤ m := (show 4096 ≤ MF by decide).trans (obligado hm h).1
  have hb : 2^i * 4096^(peso i m) ≤ 12289^(peso i m) := by
    by_contra! e
    exact (lt_irrefl _ (Cota.obligado hl hno e))
  by_contra! hn
  have hd := Nat.pow_le_pow_left hb 149
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm i 149,
      Nat.mul_comm (peso i m) 149] at hd
  have hu := Nat.mul_le_mul hd
    (Nat.pow_le_pow_left (show 4096 ≤ 12289 by decide) (94*i-149*peso i m))
  rw [mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_of_le hn] at hu
  have hs := Nat.pow_lt_pow_left separacion hi.ne'
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hs
  exact hu.not_gt hs

def corte (j : ℕ) := 94*(16+j)/149+1

def arbol (r : ℕ) : Prefijos.Arbol where
  peso n t := peso (16+n) (Cota.inicio r t)
  periodo n t i hi := by
    have he : Cota.inicio r (t+2^n) =
        Cota.inicio r t + 2^(16+i)*(9*2^(n-i)) := by
      rw [Cota.inicio, Cota.inicio, pow_add, show 2^n = 2^i * 2^(n-i) by
        rw [← pow_add, Nat.add_sub_of_le hi]]
      ring
    rw [he, (alzar _ _ _).2]
  par n t := by
    have he : Cota.inicio r (t+2^n) = Cota.inicio r t + 2^(16+n)*9 := by
      rw [Cota.inicio, Cota.inicio, pow_add]
      ring
    have ho : 3^peso (16+n) (Cota.inicio r t) % 2 = 1 :=
      Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
    rw [he, ← Nat.add_assoc, Cota.sumaPeso, Cota.sumaPeso (16+n) 1 (_ + _),
        (alzar _ _ _).1, (alzar _ _ _).2]
    simp only [peso, Nat.add_zero]
    omega

def ramas (r n : ℕ) := vivos (arbol r) corte n

theorem necesario {m : ℕ} (hm : Minimo m) (h : 1 < m) (n : ℕ) :
    Pasa (arbol (m%MF)) corte n (m/MF) := by
  intro j _
  change 94*(16+(j+1))/149+1 ≤ peso (16+(j+1)) (m%MF + MF*(m/MF))
  rw [Nat.mod_add_div, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by decide), mul_comm _ 149]
  exact pendiente hm h (by omega)

@[irreducible] def padres : Finset ℕ := pendientes.toFinset

theorem esta {r : ℕ} (hr : r ∈ pendientes) : r ∈ padres := by
  rw [padres]
  exact List.mem_toFinset.mpr hr

@[irreducible] def lista (n : ℕ) : Finset ℕ :=
  insert 1 (padres.biUnion fun r =>
    (ramas r n).image (Cota.inicio r))

theorem contiene {m n : ℕ} (hm : Minimo m) (h : m < 2^(19+n)) :
    m ∈ lista n := by
  unfold lista
  rcases eq_or_lt_of_le (show 1 ≤ m from hm.1) with e|hl
  · exact mem_insert.mpr (.inl e.symm)
  have ht : m / MF < 2^n := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < MF), mul_comm]
    rw [pow_add] at h
    exact h.trans_le (Nat.mul_le_mul_right _ (by decide : 2^19 ≤ MF))
  exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨m%MF,
    esta (obligado hm hl).2, mem_image.mpr ⟨m/MF,
      mem_filter.mpr ⟨mem_range.mpr ht, necesario hm hl n⟩, Nat.mod_add_div m MF⟩⟩))

theorem reducir {x n : ℕ} (hx : 0 < x) (h : x < 2^(19+n)) :
    ∃ m ∈ lista n, Minimo m ∧ Identicos x m ∧ m ≤ x := by
  obtain ⟨m,hm,he,hl⟩ := existe hx
  exact ⟨m,contiene (n:=n) hm (hl.trans_lt h),hm,he,hl⟩

#print axioms existe
#print axioms obligado
#print axioms pendiente
#print axioms necesario
#print axioms contiene
#print axioms reducir
end Raices
