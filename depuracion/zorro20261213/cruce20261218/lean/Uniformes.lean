import PadresCompletos
import Censo
import Desde128

/-!
  En cualquier padre fijo, incluso el de mayor peso, se domina el árbol
  por uno con peso inicial 16. Las desigualdades son para clases completas.
-/
namespace Raices
open Finset Reinicios Cota IgualdadIdentitaria Prefijos
open scoped Classical

theorem acotar (j r : ℕ) : peso j r ≤ j := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [peso]
    have := ih (Salidas.T r)
    omega

def maximo (r : ℕ) : Prefijos.Arbol where
  peso i t := (arbol r).peso i t + (16-peso 16 r)
  periodo n t i hi := by rw [(arbol r).periodo n t i hi]
  par n t := by
    rcases (arbol r).par n t with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨by rw [a],by omega⟩
    · exact .inr ⟨by omega,by rw [b]⟩

set_option maxHeartbeats 1200000 in
theorem peor (r n : ℕ) : #(ramas r n) ≤ numero n 16 := by
  have s : ramas r n ⊆ vivos (maximo r) corte n := by
    intro t ht
    obtain ⟨u,h⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨u,fun i hi => Nat.le_add_right_of_le (h i hi)⟩
  have h : 2^n < 2^(n+2)-1 := by
    have : 0 < 2^n := by positivity
    rw [pow_add]
    omega
  have e := lectura (maximo r) corte h
  have u : (maximo r).peso 0 0 = 16 := by
    change peso 16 (inicio r 0) + (16-peso 16 r) = 16
    simp [inicio, Nat.add_sub_of_le (acotar 16 r)]
  rw [Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^(n+2)),u] at e
  exact (card_le_card s).trans_eq e.symm

noncomputable def pendientePor (r n : ℕ) := (range (2^n)).filter fun t =>
  ∃ k, ¬Precio.Baja (inicio r (t+2^n*k))

theorem en_todos {r : ℕ} (hr : r ∈ padres) (n : ℕ) :
    #(pendientePor r n) ≤ numero n 16 := by
  refine (card_le_card ?_).trans (peor r n)
  intro t ht
  obtain ⟨a,k,h⟩ := mem_filter.mp ht
  have v : 1 < inicio r (t+2^n*k) := by
    have := (en_rango hr).1
    unfold inicio
    omega
  have p := (sin_socio (by omega)).mpr h
  have u : Pasa (arbol r) corte n (t+2^n*k) := by
    intro i _
    change 94*(16+(i+1))/149+1 ≤ peso (16+(i+1)) (inicio r (t+2^n*k))
    rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by decide),mul_comm _ 149]
    exact pendiente p v (by omega)
  refine mem_filter.mpr ⟨a,?_⟩
  clear p h v
  induction k with
  | zero => simpa using u
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,volver] at u
    exact ih u

set_option maxRecDepth 9000
set_option maxHeartbeats 6000000

theorem cada211 {r : ℕ} (hr : r ∈ padres) :
    1000 * #(pendientePor r 195) < 2^195 :=
  (Nat.mul_le_mul_left 1000 (en_todos hr _)).trans_lt (by decide +kernel)

theorem cada389 {r : ℕ} (hr : r ∈ padres) :
    1000000 * #(pendientePor r 373) < 2^373 :=
  (Nat.mul_le_mul_left 1000000 (en_todos hr _)).trans_lt (by decide +kernel)

#print axioms peor
#print axioms en_todos
#print axioms cada211
#print axioms cada389
end Raices
