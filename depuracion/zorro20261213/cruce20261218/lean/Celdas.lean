import CuatroCuentas

/-!
  Candidatos explícitos a mínimos de clase. El último periodo de cada
  padre se incluye completo. No se conoce qué candidatos son mínimos.
-/
namespace Letras
open Finset Raices Cota IgualdadIdentitaria

def celdas (n : ℕ) :=
  (padres ×ˢ range (2^n)).filter (fun z => (ciclo z.1 z.2 n).isSome)

def representante (z : ℕ × ℕ) := inicio z.1 z.2

def candidatos (n : ℕ) := insert 1 ((celdas n).image representante)

theorem origen {n : ℕ} {z : ℕ × ℕ} (hz : z ∈ celdas n) : z.1 ∈ padres :=
  (mem_product.mp (mem_filter.mp hz).1).1

theorem exacto (n : ℕ) : #(candidatos n) = 1 + #(celdas n) := by
  have h : Set.InjOn representante (celdas n) := by
    rintro ⟨r,x⟩ hr ⟨s,y⟩ hs he
    have a := resto_inicio (origen hr) x
    have b := resto_inicio (origen hs) y
    change inicio r x = inicio s y at he
    have u : r=s := by simpa only [he] using a.symm.trans (by rw [he]; exact b)
    apply Prod.ext u
    change x=y
    unfold inicio at he
    omega
  have ho : 1 ∉ (celdas n).image representante := by
    intro e
    obtain ⟨z,hz,t⟩ := mem_image.mp e
    have := (en_rango (origen hz)).1
    unfold representante inicio at t
    omega
  rw [candidatos,card_insert_of_notMem ho,card_image_of_injOn h,add_comm]

theorem necesario {m n : ℕ} (hm : Minimo m) (ht : m < 2^(19+n)) :
    m ∈ candidatos n := by
  by_cases h : m=1
  · exact mem_insert.mpr (.inl h)
  have u : 1<m := by have := hm.1; omega
  have a : m / MF < 2^n := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < MF), mul_comm]
    rw [pow_add] at ht
    exact ht.trans_le (Nat.mul_le_mul_right _ (by decide : 2^19 ≤ MF))
  obtain ⟨f,e,_⟩ := requerido (r:=m%MF) (t:=m/MF)
    (by change 1 < m%MF+MF*(m/MF); rwa [Nat.mod_add_div])
    (by change Minimo (m%MF+MF*(m/MF)); rwa [Nat.mod_add_div]) n
  apply mem_insert.mpr
  right
  refine mem_image.mpr ⟨(m%MF,m/MF),mem_filter.mpr ⟨mem_product.mpr
    ⟨esta (obligado hm u).2,mem_range.mpr a⟩,?_⟩,Nat.mod_add_div _ _⟩
  simp [e]

theorem cota (n : ℕ) : #(celdas n) ≤ 6800 * 2^n := by
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product,card_range,cuantos]

theorem peso_celdas (F : Ficha → ℕ) (n : ℕ) :
    masa n F = ∑ z ∈ celdas n, valor F (ciclo z.1 z.2 n) := by
  unfold celdas
  rw [sum_filter,sum_product]
  unfold masa
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  dsimp only
  cases ciclo r t n <;> simp [valor]

theorem modulo (n c : ℕ) (h : 6800*2^n < c) :
    masa n (fun f => (c+1)^f.w) % c = #(celdas n) := by
  let F (f : Ficha) := (c+1)^f.w
  have e (u : Finset (ℕ × ℕ)) (hu : u ⊆ celdas n) :
      (∑ z ∈ u, valor F (ciclo z.1 z.2 n)) ≡ #u [MOD c] := by
    induction u using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert z s hz ih =>
      rw [sum_insert hz,card_insert_of_notMem hz,Nat.add_comm #s]
      have a : c+1 ≡ 1 [MOD c] := by simp [Nat.ModEq]
      have b := (mem_filter.mp (hu (mem_insert_self z s))).2
      apply Nat.ModEq.add _ (ih (Subset.trans (subset_insert z s) hu))
      cases r : ciclo z.1 z.2 n with
      | none => simp [r] at b
      | some f => simpa [valor,F] using a.pow f.w
  rw [peso_celdas]
  exact (show _ = _ from e _ (Subset.refl _)).trans (Nat.mod_eq_of_lt ((cota n).trans_lt h))

#print axioms exacto
#print axioms necesario
#print axioms cota
#print axioms modulo
end Letras
