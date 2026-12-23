import CodexBPesoDos

/- Codex B · Recuento simultáneo de todas las alturas P en las que
   el árbol de entradas no reaparece íntegro a alturas arbitrarias.
   Vale para las mitades pares e impares de las V clásicas. -/
namespace CodexBPocasV
open Salidas Reinicios CodexBArbolCima CodexBPesoArbol CodexBOrdenV
open CodexBPesoDos CodexBCertificadoLocal CodexBCopia Finset
variable {b k i j x N H : ℕ} {s : Finset ℕ}

def Aislado (P : ℕ) := 0<P ∧ ¬Fiel (P-1)

theorem caracter (h : 0<j) (q : 3^j≤b+1) (u : Llega b j x) :
    x<b+1 ∧ 2^j≤2*3^peso j x := by
  have a : x≤b := u.2 0 h
  have g := CodexBMaximo.techo j x
  rw [u.1,PrecioCamino.bruto] at g
  refine ⟨by omega,Nat.le_of_mul_le_mul_right ?_ (by omega : 0<b+1)⟩
  have w := Nat.le_mul_of_pos_left (b+1) (by positivity : 0<3^peso j x)
  linarith only [g,q,w,Nat.mul_le_mul_left (3^peso j x) (show x≤b+1 by omega),Nat.zero_le (2^j)]

theorem interior (h : 0<k) (q : 3^(20*k)≤b+1) (u : ¬Fiel b) (t : b+1≤N) :
    b+1 ∈ (caras k N).image (iterar (20*k)) := by
  have r : ¬Corto b (20*k) := fun f=>u (corto (by omega) q f)
  unfold Corto at r
  push Not at r
  obtain ⟨z,_,_,i,e,g,l⟩ := r
  obtain ⟨d,w⟩ := Nat.exists_eq_add_of_le l
  have v : Llega b (d+20*k) z := by rw [add_comm,←w];exact ⟨e,g⟩
  have f := cola v
  obtain ⟨a,s⟩ := caracter (by omega) q f
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (a.trans_le t),s⟩,f.1⟩

theorem global (p : 0<k) (q : 2^(33*k)≤N)
    (u : ∀ P∈s, P≤N ∧ Aislado P) : s.card*2^k≤5*N := by
  have t : s ⊆ range (3^(20*k)) ∪ (caras k N).image (iterar (20*k)) := by
    intro P m
    obtain ⟨e,a,g⟩ := u P m
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
    rcases lt_or_ge (b+1) (3^(20*k)) with l|l
    · exact mem_union_left _ (mem_range.mpr l)
    exact mem_union_right _ (interior p l g e)
  have v := (card_le_card t).trans (card_union_le _ _)
  rw [card_range] at v
  have r := v.trans (Nat.add_le_add_left card_image_le _)
  have a := Nat.mul_le_mul_right (2^k) r
  rw [add_mul] at a
  have l : 3^(20*k)*2^k≤N := by
    apply le_trans _ q
    rw [pow_mul,pow_mul,←mul_pow]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have w := pocas ((Nat.pow_le_pow_right (by decide) (show 20*k≤33*k by omega)).trans q)
  omega

theorem caracterizacion (b : ℕ) :
    Aislado (b+1) ↔ ∃ B, ∀ c≥B, ∀ f, ¬Copia b c f := by
  simp only [Aislado,Nat.zero_lt_succ,true_and,Nat.add_sub_cancel,
    CodexBFielCopia.equivalencia]
  push Not
  rfl

end CodexBPocasV

#print axioms CodexBPocasV.interior
#print axioms CodexBPocasV.global
#print axioms CodexBPocasV.caracterizacion
