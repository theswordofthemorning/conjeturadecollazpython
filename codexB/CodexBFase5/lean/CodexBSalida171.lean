import CodexBMediaDesfase

/- Codex B · El precio a la fecha 29 del entero 171 es menor
   que a la fecha 2. La altura física crece de 386 a 395. -/
namespace CodexBSalida171
open Salidas Reinicios CodexBRecordPrecio CodexBDesfaseV CodexBPermanentePrecio
variable {b : ℕ}

theorem testigo : iterar 2 171=386 ∧ peso 2 171=2 ∧ iterar 29 171=395 ∧
    peso 29 171=19 ∧ (∀ i<29, iterar i 171≤386) ∧ Mayor 171 29 2 := by
  unfold Mayor
  decide +kernel

theorem pierde (l : 386≤b) (u : b<395) : Desfase 171 b := by
  obtain ⟨_,_,e,_,f,g⟩ := testigo
  refine ⟨by omega,29,⟨by omega,fun i h=>(f i h).trans l⟩,?_⟩
  intro r
  exact g.not_ge (r.2 2 (by decide)).le

theorem sigue (l : 395≤b) (u : b<593) : ¬Desfase 171 b := by
  have w : iterar 30 171=593 ∧ (∀ i<30, iterar i 171≤395) ∧
      (∀ i<30, Mayor 171 i 30) := by unfold Mayor;decide +kernel
  have v : SaleEn 171 b 30 := ⟨by rw [w.1];exact u,fun i t=>(w.2.1 _ t).trans l⟩
  rintro ⟨_,j,g,f⟩
  exact f ((unica v g) ▸ (show Record 171 30 from ⟨by decide,w.2.2⟩))

theorem caduca : ¬Permanente 171 := by
  intro g
  have e : iterar 10 171=41 ∧ 3^peso 10 171<2^10 := by decide
  exact g.2 10 ⟨41,0,by decide,e.1.symm,.inl (by simpa [peso] using e.2)⟩

end CodexBSalida171

#print axioms CodexBSalida171.pierde
#print axioms CodexBSalida171.sigue
#print axioms CodexBSalida171.caduca
