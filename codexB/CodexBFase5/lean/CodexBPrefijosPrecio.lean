import CodexBParejaPrecio

/- Codex B · Un líder de precio de una sola cima tuvo que conservar
   toda su altura de precio hasta la llegada, incluso en fechas
   que no batían récord. -/
namespace CodexBPrefijosPrecio
open Salidas Reinicios CodexBRecordPrecio CodexBRecordCercano CodexBCimaBaja
open CodexBPrecioTecho CodexBCabezaRecord CodexBUmbralArbol CodexBArbolCima
open CodexBFranja CodexBPrimerExceso CodexBPesoArbol CodexBImparesDistintos
variable {x y i j n k P b : ℕ}

theorem entrada (p : 0<x) (g : Record x j) (e : iterar j x=b+1) :
    Rama b 0 (b+1) j x :=
  (rama_raiz _ _ _).mpr ⟨⟨p,e,.inr g⟩,g.1⟩

theorem datos (d : Dirige x j) : 0<x ∧ Record x j :=
  ⟨d.1.1.1,d.1.1.2.2.resolve_left d.1.2.1.ne'⟩

theorem antes (d : Dirige x j) {a : ℕ} (p : 0<a) (l : a≤j) :
    2^a<3^peso a x := by
  obtain ⟨u,h⟩ := datos d
  have w : 2^j<3^peso j x := by simpa [Mayor,peso] using h.2 0 h.1
  rcases l.eq_or_lt with rfl|l
  · exact w
  by_contra! t
  have m := margen p t
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l.le
  have q : Record (iterar a x) r :=
    ⟨by omega,fun i g=>(salta a x i r).mp (h.2 _ (by omega))⟩
  have f := BasesPadres.positivo (a+r) _ u
  have g := entrada (BasesPadres.positivo _ _ u) q
    (b:=iterar (a+r) x-1) (by rw [←sumar];omega)
  refine d.2 _ _ g (.inl ?_)
  rw [Cota.sumaPeso,pow_add 2,pow_add 3,mul_left_comm]
  rw [mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right m (by positivity)

theorem sube (d : Dirige x j) (l : i≤j) : x≤ iterar i x := by
  rcases Nat.eq_zero_or_pos i with rfl|p
  · exact le_rfl
  exact Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right x (antes d p l).le).trans (BasesPadres.cota _ _)) (by positivity)

theorem primera (g : Fisico P x) (h : Llega (P-1) j x) (l : i<j) :
    x≤ iterar i x := by
  have r : Sale (P-1) (iterar i x) P :=
    CodexBPermanencia.tras (fun k t=>h.2 _ (t.trans l)) g.2.2.1
  exact le_of_not_gt (fun f=>g.2.2.2 _ (BasesPadres.positivo i _ g.1) f r)

theorem lider (g : Precio P x) : ∃ j, Dirige x j ∧ iterar j x=P := by
  obtain ⟨j,h⟩ := g
  have e := h.1.1.2.1
  have u := h.1.1.1
  have l := (original h.1.1).2 0 h.1.2.1
  have p : x≤P-1 := l
  have f : iterar j x=P := by omega
  exact ⟨j,by unfold Dirige;rw [f];exact h,f⟩

theorem sitio_primero (v : Dirige x j) (w : iterar j x=P) : Llega (P-1) j x :=
  llega (datos v).1 (datos v).2 (by have := BasesPadres.positivo j _ (datos v).1;omega)

end CodexBPrefijosPrecio

#print axioms CodexBPrefijosPrecio.antes
#print axioms CodexBPrefijosPrecio.sube
#print axioms CodexBPrefijosPrecio.primera
#print axioms CodexBPrefijosPrecio.lider

