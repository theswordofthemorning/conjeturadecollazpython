import CodexBBrechaEntera

/- Codex B · Concordancia de orden en todo un árbol. Se hereda
   al bajar a una raíz interior. Una inversión se conserva hacia
   arriba a lo largo de cada récord físico posterior. -/
namespace CodexBOrdenV
open Salidas Reinicios CodexBPrimerExceso CodexBArbolCima CodexBPesoArbol
open CodexBPrecioTecho CodexBRecordPrecio CodexBPoda CodexBCertificadoLocal
open CodexBFranja CodexBEtiquetasV CodexBPrefijosPrecio
variable {b c H x y i j d P : ℕ}

def Fiel (b : ℕ) := ∀ ⦃x y i j⦄, Llega b i x → Llega b j y → x≤y → ¬Mejora x i y j

theorem corto (h : 0<H) (q : 3^H≤b+1) (f : Corto b H) : Fiel b := by
  intro x y i j p r w g
  have t := CodexBBrechaEntera.orden h q (menos h f p).le (menos h f r).le p.1 r.1 w
  unfold Mejora at g
  omega

theorem sube (p : Llega b i x) (q : Llega c d (b+1)) : Llega c (i+d) x := by
  have v := tope (fin q)
  refine ⟨by rw [sumar,p.1,q.1],?_⟩
  intro j l
  rcases lt_or_ge j i with t|t
  · have := p.2 _ t;omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [sumar,p.1]
  exact q.2 _ (by omega)

theorem hereda (p : Fiel c) (e : Zona c (b+1)) : Fiel b := by
  obtain ⟨d,r⟩ := hasta e
  intro x y i j a g l t
  exact p (sube a r) (sube g r) l (CodexBOrdenPrecio.sigue (g.1.trans a.1.symm) t d)

theorem pendiente (p : Fiel b) (h : Llega b i x) : 2^i≤3^peso i x := by
  have w := p h (show Llega b 0 (b+1) from ⟨rfl,by simp⟩) (tope (fin h))
  exact le_of_not_gt (fun g=>w (.inl (by simpa [peso] using g)))

theorem conserva (p : Fiel b) (h : Llega b i x) : Ligera i x := by
  induction i generalizing x with
  | zero => trivial
  | succ i ih => exact ⟨pendiente p h,ih (fin_mas h)⟩

theorem record (p : Fiel b) (h : Llega b i x) (u : 0< i) : Record x i :=
  ⟨u,(CodexBPodaRecord.record _ _).mp (conserva p h)⟩

theorem cabeza (p : Fiel (P-1)) (a : Fisico P x) : Precio P x := by
  obtain ⟨j,e,g⟩ := hasta a.2.2.1
  have l := a.2.1
  have v := a.1
  have t : Llega (P-1) j x := ⟨by omega,g⟩
  have u : 0<j := by by_contra! f;rw [show j=0 by omega,iterar] at e;omega
  refine ⟨j,entrada v (record p t u) t.1,?_⟩
  intro i y w h
  have r := CodexBUmbralArbol.original w.1
  exact p t r (le_of_not_gt (fun f=>a.2.2.2 _ w.1.1 f (by
    have q := fin r
    unfold Zona at q
    rwa [Nat.sub_add_cancel (by omega : 1≤P)] at q))) h

theorem misma (p : Fiel (P-1)) (u : Fisico P x) (w : Precio P y) : x=y :=
  (precio (bajo u).1).unique (cabeza p u) w

end CodexBOrdenV

#print axioms CodexBOrdenV.corto
#print axioms CodexBOrdenV.hereda
#print axioms CodexBOrdenV.conserva
#print axioms CodexBOrdenV.misma
