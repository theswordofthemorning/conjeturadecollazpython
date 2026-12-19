import CalculoLetras

/-!
  Extensión de la criba a familias infinitas de parámetros.
  Una casilla representa todos sus levantamientos. El reloj de la reunión
  puede depender de cada levantamiento.
-/
namespace Letras
open Finset Raices Cota IgualdadIdentitaria QuinceMenos

def moduloTotal (n : ℕ) := MF * 2^n
def abiertas (n : ℕ) := (celdas n).image representante

theorem cuenta_abiertas (n : ℕ) : 1 + #(abiertas n) = resultado n := by
  have e : 1 ∉ abiertas n := by
    intro h
    obtain ⟨z,hz,t⟩ := mem_image.mp h
    have := (en_rango (origen hz)).1
    unfold representante inicio at t
    omega
  rw [← leer]
  change 1 + #(abiertas n) = #(insert 1 (abiertas n))
  rw [card_insert_of_notMem e,Nat.add_comm]

theorem dentro (n : ℕ) : abiertas n ⊆ range (moduloTotal n) := by
  intro x h
  obtain ⟨⟨r,t⟩,he,rfl⟩ := mem_image.mp h
  have a : r < MF := (en_rango (origen he)).2
  have b : t < 2^n := mem_range.mp (mem_product.mp (mem_filter.mp he).1).2
  refine mem_range.mpr (lt_of_lt_of_le ?_ (Nat.mul_le_mul_left MF b))
  change r + MF*t < MF*(t+1)
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem sobra (n r t : ℕ) :
    ciclo r (t%2^n) n = ciclo r t n := by
  have z (i k : ℕ) : ciclo r (i + 2^n*k) n = ciclo r i n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ←Nat.add_assoc,periodo le_rfl,ih]
  exact (z (t%2^n) (t/2^n)).symm.trans (by rw [Nat.mod_add_div])

theorem fila {m : ℕ} (h : 1<m) (hm : Minimo m) (n : ℕ) :
    m%moduloTotal n ∈ abiertas n := by
  let r := m%MF
  let t := m/MF
  have hr : r ∈ padres := esta (Raices.obligado hm h).2
  have em : inicio r t = m := Nat.mod_add_div m MF
  obtain ⟨f,e,_⟩ := requerido (r:=r) (t:=t) (by rwa [em]) (by rwa [em]) n
  have z : (r,t%2^n) ∈ celdas n := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,mem_range.mpr (Nat.mod_lt _ (by positivity))⟩,
      by simp [sobra,e]⟩
  have u := mem_range.mp (dentro n (mem_image_of_mem representante z))
  refine mem_image.mpr ⟨_,z,?_⟩
  have a : m = representante (r,t%2^n) + moduloTotal n*(t/2^n) := by
    change m = r + MF*(t%2^n) + MF*2^n*(t/2^n)
    rw [Nat.mul_assoc,Nat.add_assoc, ←Nat.mul_add,Nat.mod_add_div]
    exact em.symm
  exact ((congrArg (· % moduloTotal n) a).trans
    ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt u))).symm

theorem cubre {m n : ℕ} (h : 1<m) (a : m%moduloTotal n ∉ abiertas n) :
    Precio.Baja m := by
  by_contra v
  exact a (fila h ((sin_socio (by omega)).mpr v) n)

open scoped Classical

def Resuelta (n r : ℕ) :=
  ∀ t, 1 < r + moduloTotal n*t → Precio.Baja (r + moduloTotal n*t)

theorem completas (n : ℕ) :
    moduloTotal n ≤ #((range (moduloTotal n)).filter (Resuelta n)) + #(abiertas n) := by
  let u := range (moduloTotal n)
  have s : u \ abiertas n ⊆ u.filter (Resuelta n) := by
    intro r hr
    obtain ⟨hv,ha⟩ := mem_sdiff.mp hr
    refine mem_filter.mpr ⟨hv, fun t h => cubre (n:=n) h ?_⟩
    rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hv)]
  have e := card_le_card s
  rw [card_sdiff_of_subset (dentro n),card_range] at e
  exact Nat.sub_le_iff_le_add.mp e

#print axioms cuenta_abiertas
#print axioms dentro
#print axioms fila
#print axioms cubre
#print axioms completas
end Letras
