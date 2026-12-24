import CodexBAvocetasMascaras

/- Codex B · R661 · Avocetas. Cada profundidad tiene un representante menor que el corte más un período, simultáneamente para todos los prefijos seleccionados. -/
namespace CodexBAvocetasRepresentante
open CodexBAvocetasRelojCircular
open CodexBAvocetasMascaras

def indice (B r d : ℕ) := if d<B then d else B+(d-B)%r
def limite (M P e h s : ℕ) := desde M P e h+vueltas e*s

variable {x h s M P e d p q B r : ℕ}

theorem menor (v : 0<r) (B d : ℕ) : indice B r d<B+r := by
  unfold indice
  split
  · omega
  have := Nat.mod_lt (d-B) v
  omega

theorem mismo (g : Ciclo x h s M) (u : p≤P) (v : q≤P) (e d : ℕ) :
    mascara x d e p q =
      mascara x (indice (desde M P e h) (vueltas e*s) d) e p q := by
  unfold indice
  split
  · rfl
  next f =>
    let b := desde M P e h
    let t := vueltas e*s
    have z : d = b+(d-b)%t+(d-b)/t*t := by
      have l := Nat.mod_add_div (d-b) t
      have o : b≤d := le_of_not_gt f
      rw [mul_comm ((d-b)/t)]
      omega
    conv_lhs => rw [z]
    exact varias g u v (Nat.le_add_right ..) _

theorem tabla (g : Ciclo x h s M) (P e d : ℕ) :
    ∃ j<limite M P e h s, ∀ p≤P, ∀ q≤P,
      mascara x d e p q=mascara x j e p q :=
  ⟨_,menor (Nat.mul_pos (positiva e) g.longitud) _ _,fun _ u _ v=>mismo g u v e d⟩

theorem universal (g : Ciclo x h s M) (P e : ℕ) (A : (ℕ → ℕ → Bool) → Prop)
    (respeta : ∀ F G : ℕ → ℕ → Bool, (∀ p≤P, ∀ q≤P, F p q=G p q) → A G → A F) :
    (∀ d, A (mascara x d e)) ↔ (∀ d<limite M P e h s, A (mascara x d e)) := by
  constructor
  · exact fun b d _=>b d
  intro b d
  obtain ⟨j,t,v⟩ := tabla g P e d
  exact respeta _ _ v (b j t)

end CodexBAvocetasRepresentante
#print axioms CodexBAvocetasRepresentante.menor
#print axioms CodexBAvocetasRepresentante.mismo
#print axioms CodexBAvocetasRepresentante.tabla
#print axioms CodexBAvocetasRepresentante.universal
