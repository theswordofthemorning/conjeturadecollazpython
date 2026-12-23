import CodexBGiroDeDosCasillas

/- Codex B · Si la altura de la palabra previa permanece en una
   banda compacta, basta una lista finita de prolongaciones. -/
namespace CodexBBandaDeDosCasillas
open CodexBUltimoBrazo (V)
open CodexBGiroDeDosCasillas (elige escala)
variable {L U : ℝ}

def dentro (L U q : ℝ) := L+(U-L)/3<q ∧ q<U-(U-L)/3

theorem compara (d : L<U) (z : ℝ) (h : 0<z) (p : 0<L) (c s A : ℕ) :
    ∃ a b, A≤a ∧ 3^(c+1)∣2^b*V s+1 ∧ dentro L U (z*escala a b) :=
  elige c s A h (L:=L+(U-L)/3) (U:=U-(U-L)/3) (by linarith) (by linarith)

theorem uniforme (c s A : ℕ) (p : 0<L) (d : L<U) (C : ℝ) :
    ∃ B, ∀ z : ℝ, 1≤z → z≤C →
      ∃ a b, A≤a ∧ a+b≤B ∧ 3^(c+1)∣2^b*V s+1 ∧ dentro L U (z*escala a b) := by
  classical
  let I := {i : ℕ × ℕ // A ≤ i.1 ∧ 3^(c+1)∣2^i.2*V s+1}
  let D (i : I) := {z : ℝ | dentro L U (z*escala i.val.1 i.val.2)}
  have o (i : I) : IsOpen (D i) :=
    (isOpen_lt continuous_const (continuous_id.mul continuous_const)).inter
    (isOpen_lt (continuous_id.mul continuous_const) continuous_const)
  have f : Set.Icc (1:ℝ) C ⊆ ⋃ i, D i := by
    intro z h
    obtain ⟨a,b,t,m,v⟩ := compara d z (zero_lt_one.trans_le h.1) p c s A
    exact Set.mem_iUnion.mpr ⟨⟨(a,b),t,m⟩,v⟩
  obtain ⟨S,h⟩ := isCompact_Icc.elim_finite_subcover D o f
  refine ⟨S.sup (fun i=>i.val.1+i.val.2),fun z l u=>?_⟩
  obtain ⟨i,v⟩ := Set.mem_iUnion.mp (h ⟨l,u⟩)
  obtain ⟨g,t⟩ := Set.mem_iUnion.mp v
  exact ⟨_,_,i.property.1,Finset.le_sup (f:=fun j : I=>j.val.1+j.val.2) g,i.property.2,t⟩

end CodexBBandaDeDosCasillas
#print axioms CodexBBandaDeDosCasillas.compara
#print axioms CodexBBandaDeDosCasillas.uniforme
