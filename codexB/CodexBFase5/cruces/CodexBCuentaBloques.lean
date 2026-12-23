import CodexBGaoEnBloque

/- Codex B · Cada fila fallida necesita un borde fallido. Las filas
   contiguas sólo comparten el punto extremo y nunca un borde. -/
namespace CodexBCuentaBloques
open CodexBGaoEnBloque Hienas Finset
open scoped Classical
noncomputable section
variable {u b k : ℕ}

def aciertos (d : ℕ) :=
  (range (2^d-1)).filter fun n=>∃ j, j≤d ∧ coalescen n j
def fallos (d : ℕ) := range (2^d)\aciertos d
def mal (u b k : ℕ) := (range (2^k)).filter fun t=>¬Fila (u*2^b) (b+k) t
def bien (u b k : ℕ) := (range (2^k)).filter fun t=>Fila (u*2^b) (b+k) t

theorem sumaGao (d : ℕ) : (fallos d).card+(aciertos d).card=2^d := by
  have h : aciertos d ⊆ range (2^d) :=
    (filter_subset _ _).trans (range_mono (Nat.sub_le _ _))
  exact (card_sdiff_add_card_eq_card h).trans (card_range _)

theorem sumaFilas (u b k : ℕ) : (bien u b k).card+(mal u b k).card=2^k :=
  (card_filter_add_card_filter_not (s:=range (2^k)) _).trans (card_range _)

theorem cuenta (u b k : ℕ) :
    (mal u b k).card≤u*(fallos (b+k)).card := by
  let M := u*2^b
  let D := 2^(b+k)
  have p : 0<D := Nat.two_pow_pos _
  have g (t : ℕ) (l : t∈mal u b k) :
      ∃ x, t*M≤x ∧ x<(t+1)*M ∧ ¬Acierto (b+k) (x%D) :=
    fallo (mem_filter.mp l).2
  let x (t : ℕ) := if l : t∈mal u b k then (g t l).choose else 0
  have v {t : ℕ} (l : t∈mal u b k) :
      x t/M=t ∧ x t/D<u ∧ x t%D∈fallos (b+k) := by
    obtain ⟨lo,hi,h⟩ := (g t l).choose_spec
    rw [show x t=(g t l).choose by simp [x,l]]
    have a : t+1≤2^k := mem_range.mp (mem_filter.mp l).1
    refine ⟨Nat.div_eq_of_lt_le lo hi,(Nat.div_lt_iff_lt_mul p).mpr ?_,
      mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ p),fun e=>h (mem_filter.mp e).2⟩⟩
    have b1 : 2^k*M=u*D := by unfold M D;rw [pow_add];ring
    exact hi.trans_le ((Nat.mul_le_mul_right M a).trans b1.le)
  have z : (mal u b k).card≤(range u ×ˢ fallos (b+k)).card := by
    apply card_le_card_of_injOn (fun t=>(x t/D,x t%D))
    · intro t e
      exact mem_product.mpr ⟨mem_range.mpr (v e).2.1,(v e).2.2⟩
    intro t l r e a
    have q : x t/D=x r/D := congrArg Prod.fst a
    have w : x t%D=x r%D := congrArg Prod.snd a
    have f : x t=x r := by
      have f1 := Nat.mod_add_div (x t) D
      rw [q,w,Nat.mod_add_div] at f1
      exact f1.symm
    exact (v l).1.symm.trans ((congrArg (·/M) f).trans (v e).1)
  rwa [card_product,card_range] at z

end
end CodexBCuentaBloques
#print axioms CodexBCuentaBloques.sumaGao
#print axioms CodexBCuentaBloques.sumaFilas
#print axioms CodexBCuentaBloques.cuenta
