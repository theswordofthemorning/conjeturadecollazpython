import CodexBFilaExactaV

/- Codex B · En cualquier posición intermedia, lo que viene antes
   elige tritos y lo que viene después elige bits. Es una sola
   subfamilia y la misma variable n la recorre sin saltos. -/
namespace CodexBCasillaIntermedia
open CodexBArranque CodexBNudoDeV CodexBListaLibre CodexBFilaExactaV
open CodexBAjusteEnlace CodexBLecturaDeLista
attribute [local irreducible] QuinceMenos.pendientes
variable {r t s u v a b c f : ℕ} {L J : List ℕ}

theorem anchoB (L J : List ℕ) (s t : ℕ) :
    B s (L++t::J)=B t L+B s J := by
  induction L with
  | nil => simp only [List.nil_append,B]
  | cons _ _ ih => simp only [List.cons_append,B,ih,add_assoc]

theorem anchoH (L J : List ℕ) (r t : ℕ) :
    H r (L++t::J)=H r L+H t J := by
  induction L generalizing r with
  | nil => simp only [List.nil_append,H]
  | cons _ _ ih => simp only [List.cons_append,H,ih,add_assoc]

theorem casilla (l : Exacta t r L a b) (d : Exacta s t J c f) (m : ℕ) :
    ((∃ x, Tira t r L x (P t m)) ∧ (∃ y, Tira s t J (P t m) y)) ↔
    m%3^H r L=b ∧ m%2^B s J=c := by rw [hasta l,desde d]

theorem pasa (p : Exacta s r (L++t::J) u v)
    (l : Exacta t r L a b) (d : Exacta s t J c f) :
    ∃ m<2^B s J*3^H r L, ∀ n,
      let x := P r (u+2^B s (L++t::J)*n)
      let y := P s (v+3^H r (L++t::J)*n)
      let z := P t (m+2^B s J*3^H r L*n)
      Tira t r L x z ∧ Tira s t J z y := by
  obtain ⟨i,e,j,g,h⟩ := rectangulo (Nat.Coprime.pow _ _ (by decide))
    (by positivity) (by positivity) l.2.1 d.1
  have w := exacta_en l i
  rw [h] at w
  obtain ⟨n0,h0,k0⟩ := (p.2.2 _ _).mp (junta w (exacta_en d j))
  have ua : a+2^B t L*i=u := by
    have q : a+2^B t L*i<2^B s (L++t::J) := by
      rw [anchoB,pow_add]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ e)
      have := l.1
      rw [Nat.mul_succ];omega
    rw [←Nat.mod_eq_of_lt q,h0,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.1]
  have vf : f+3^H t J*j=v := by
    have q : f+3^H t J*j<3^H r (L++t::J) := by
      rw [anchoH,add_comm (H r L),pow_add]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ g)
      have := d.2.1
      rw [Nat.mul_succ];omega
    rw [←Nat.mod_eq_of_lt q,k0,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.1]
  refine ⟨c+2^B s J*j,?_,fun n=>?_⟩
  · apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ g)
    have := d.1
    rw [Nat.mul_succ];omega
  dsimp only
  constructor
  · rw [←ua,←h,anchoB,pow_add,
        show a+2^B t L*i+2^B t L*2^B s J*n=a+2^B t L*(i+2^B s J*n) by ring,
        show b+3^H r L*i+2^B s J*3^H r L*n=b+3^H r L*(i+2^B s J*n) by ring]
    exact exacta_en l _
  rw [←vf,anchoH,pow_add,
      show c+2^B s J*j+2^B s J*3^H r L*n=c+2^B s J*(j+3^H r L*n) by ring,
      show f+3^H t J*j+3^H r L*3^H t J*n=f+3^H t J*(j+3^H r L*n) by ring]
  exact exacta_en d _

end CodexBCasillaIntermedia
#print axioms CodexBCasillaIntermedia.anchoB
#print axioms CodexBCasillaIntermedia.anchoH
#print axioms CodexBCasillaIntermedia.casilla
#print axioms CodexBCasillaIntermedia.pasa
