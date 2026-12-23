import CodexBColumnasDePadres
import CodexBCuarentaYCuatroPorDestino

/- Codex B · La misma selección de filas sirve para cada padre,
   incluso al condicionar por cualquier destino global existente. -/
namespace CodexBTodosLosCrucesPorDestino
open Filter Topology
open CodexBColumnasDePadres (Columnas Padres num lazo filas)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedDePlazo (grupo)
open CodexBVentanaPorCortes (aumenta)
open CodexBCuarentaYCuatroPorDestino (en proporcion)
open CodexBMediaComun (Comun)
open CodexBClaseComun (Clase)
variable (K : Columnas) {z : ℕ}

def toda (z n : ℕ) := ∀ r, grupo 45 (num K r n) z
def alguna (z n : ℕ) := ∃ r, grupo 45 (num K r n) z

theorem misma (z n : ℕ) : (toda K z n ↔ en z n) ∧ (alguna K z n ↔ en z n) := by
  let a : Padres := ⟨_,CodexBEncuentroDieciseis.en CodexBHendidura44.base27 |>.1⟩
  have h (r : Padres) := aumenta (by decide : 44≤45) (lazo K r n)
  have g (p : en z n) (r : Padres) : grupo 45 (num K r n) z := .trans _ _ _ (.symm _ _ (h r)) p
  exact ⟨⟨fun p=>.trans _ _ _ (h a) (p a),g⟩,⟨fun ⟨r,p⟩=>.trans _ _ _ (h r) p,fun p=>⟨a,g p a⟩⟩⟩

theorem ley (p : viajero z) : ∃ μ, 0<μ ∧ Comun (Clase z) μ ∧
    Comun (toda K z) μ ∧ Comun (alguna K z) μ := by
  obtain ⟨μ,l,a,f⟩ := proporcion p
  rw [show toda K z=en z from funext fun n=>propext (misma K z n).1,
      show alguna K z=en z from funext fun n=>propext (misma K z n).2]
  exact ⟨μ,l,a,f,f⟩

theorem muchas (p : viajero z) : ∃ ε:ℝ, 0<ε ∧ ∀ i u : ℕ, 0<u →
    ∀ᶠ N : ℕ in atTop, ∃ s : Finset ℕ, ε*N<s.card ∧
      (∀ n∈s, n<N ∧ toda K z (i+u*n)) ∧
      ∀ n∈s, ∀ m∈s, ∀ r t, grupo 44 (num K r (i+u*n)) (num K t (i+u*m)) → n=m := by
  obtain ⟨ε,l,g⟩ := CodexBCuarentaYCuatroPorDestino.muchas p
  refine ⟨ε,l,fun i u q=>?_⟩
  filter_upwards [g i u q] with N h
  obtain ⟨s,j,f,_⟩ := h
  refine ⟨s,j,fun n b=>⟨(f n b).1,(misma K _ _).1.mpr (f n b).2⟩,?_⟩
  intro n _ m _ r t e
  exact Nat.eq_of_mul_eq_mul_left q (Nat.add_left_cancel ((filas K r t _ _).mp e))

end CodexBTodosLosCrucesPorDestino
#print axioms CodexBTodosLosCrucesPorDestino.misma
#print axioms CodexBTodosLosCrucesPorDestino.ley
#print axioms CodexBTodosLosCrucesPorDestino.muchas
