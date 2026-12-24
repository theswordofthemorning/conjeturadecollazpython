import CodexBAvocetasCuadrados

/- Codex B · R695 · Avocetas. En toda profundidad al menos 54 hay un bloque diádico positivo de longitud 2^⌊d/2⌋ sin un solo acierto, para todos los k a la vez. -/
namespace CodexBAvocetasHuecoExponencial
open Finset
open scoped Classical
open CodexBAvocetasColumnasVisibles (vistas dos)
open CodexBAvocetasDosBordes (Ventana)
open CodexBAvocetasCuadrados (pocas)

theorem vacio (S : Finset ℕ) {m n : ℕ} (p : 0<m) (l : S.card+1<n) :
    ∃ b, 0<b ∧ b<n ∧ ∀ i<m, m*b+i ∉ S := by
  let U := S.image (fun i=>i/m)
  have a : U.card≤S.card := card_image_le
  have z : ¬range n ⊆ insert 0 U := by
    intro h
    have v := (Finset.card_le_card h).trans (card_insert_le ..)
    rw [card_range] at v
    omega
  obtain ⟨b,g,r⟩ := Finset.not_subset.mp z
  have u : b≠0 := fun e=>r (by simp [e])
  refine ⟨b,by omega,mem_range.mp g,fun i h f=>?_⟩
  exact r (mem_insert_of_mem (mem_image.mpr ⟨_,f,by
    simp only [Nat.mul_add_div p,Nat.div_eq_of_lt h,add_zero]⟩))

theorem bloque {d : ℕ} (u : 54≤d) :
    ∃ b, 0<b ∧ 2^(d/2)*(b+1)≤2^d ∧
      ∀ i<2^(d/2), ∀ k, ¬Ventana d (2^(d/2)*b+i) k := by
  obtain ⟨b,p,t,f⟩ := vacio (vistas d) (m:=2^(d/2)) (by positivity) (pocas u)
  have z : 2^(d/2)*(b+1)≤2^d := by
    have g := Nat.mul_le_mul_left (2^(d/2)) (show b+1≤2^(d-d/2) from t)
    rw [←pow_add,show d/2+(d-d/2)=d by omega] at g
    exact g
  refine ⟨b,p,z,fun i l k h=>?_⟩
  rw [Nat.mul_succ] at z
  have c : 2^(d/2)*b+i<2^d := by omega
  exact f i l (mem_filter.mpr ⟨mem_range.mpr c,(dos c).mpr ⟨k,h⟩⟩)

end CodexBAvocetasHuecoExponencial
#print axioms CodexBAvocetasHuecoExponencial.vacio
#print axioms CodexBAvocetasHuecoExponencial.bloque
