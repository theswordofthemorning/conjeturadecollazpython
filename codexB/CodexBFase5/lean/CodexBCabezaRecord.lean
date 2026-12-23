import CodexBRecordFinito

/- Codex B · Si un nombre encabeza una llegada récord por precio,
   ya tuvo que encabezar cada uno de sus récords anteriores. -/
namespace CodexBCabezaRecord
open Salidas Reinicios CodexBRecordPrecio CodexBFranja CodexBRecordFinito
open CodexBRecordCercano CodexBPrecioTecho CodexBPermanentePrecio
open CodexBUmbralArbol CodexBLecturaCima CodexBParejaFranja
variable {x y N M j i r k n b D : ℕ}

def Dirige (x j : ℕ) := Izquierda (iterar j x-1) j x
def Acepta (N x : ℕ) := 0<x ∧ x≤N ∧ ∃ j, Cruce x N j ∧ Dirige x j

theorem traslada (e : iterar i y=iterar j x) (q : Record y i)
    (u : Record x (j+r)) : Record y (i+r) := by
  refine ⟨by have := q.1;omega,?_⟩
  intro a l
  rcases lt_or_ge a i with h|h
  · cases r with
    | zero => exact q.2 _ h
    | succ r =>
      have f : Mayor y i (i+(r+1)) := by
        change Mayor y (i+0) (i+(r+1))
        rw [salta,e,←salta]
        exact u.2 _ (by omega)
      have g := q.2 _ h
      unfold Mayor at *
      apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
      rw [mul_left_comm]
      exact (Nat.mul_lt_mul_of_pos_left g (by positivity)).trans_le
        (by rw [mul_left_comm (2^(i+(r+1))),mul_left_comm (2^i) (2^a)]
            exact Nat.mul_le_mul_left _ f.le)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [salta,e,←salta]
  exact u.2 _ (by omega)

theorem cabeza (p : 0<x) (h : Permanente x) (r : Record x j) : Dirige x j := by
  have u := BasesPadres.positivo j x p
  refine ⟨(rama_raiz _ _ _).mpr ⟨⟨p,by omega,.inr r⟩,r.1⟩,?_⟩
  intro i z w g
  exact h.2 j ⟨z,i,w.1.1,by have := w.1.2.1;omega,g⟩

theorem antes (q : Record x j) (l : j≤n) (a : Dirige x n) : Dirige x j := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  have p := a.1.1.1
  have u := BasesPadres.positivo j x p
  have v := BasesPadres.positivo (j+r) x p
  have g := a.1.1.2.2.resolve_left a.1.2.1.ne'
  refine ⟨(rama_raiz _ _ _).mpr ⟨⟨p,by omega,.inr q⟩,q.1⟩,?_⟩
  intro i y w t
  have e : iterar i y=iterar j x := by have := w.1.2.1;omega
  have f := w.1.2.2.resolve_left w.2.1.ne'
  have z := traslada e f g
  have h : iterar (i+r) y=iterar (j+r) x-1+1 := by rw [sumar,e,←sumar];omega
  exact a.2 _ _ ((rama_raiz _ _ _).mpr ⟨⟨w.1.1,h,.inr z⟩,z.1⟩)
    (CodexBOrdenPrecio.sigue e t r)

theorem turno (q : Cruce x M i) (v : Cruce x N j) (l : M≤N) : i≤j := by
  by_contra! h
  exact (v.1.trans_le (q.2 _ h)).not_ge (Nat.mul_le_mul_left _ l)

theorem temprano (v : Cruce x N j) (l : M≤N) : ∃ i≤j, Cruce x M i := by
  have t : ∃ i, 2^i*M<3^peso i x*x := ⟨j,(Nat.mul_le_mul_left _ l).trans_lt v.1⟩
  have h : Cruce x M (Nat.find t) :=
    ⟨Nat.find_spec t,fun _ a=>le_of_not_gt (Nat.find_min t a)⟩
  exact ⟨_,turno h v l,h⟩

theorem decrece (q : Acepta N x) (u : x≤M) (l : M≤N) : Acepta M x := by
  obtain ⟨p,_,j,v,a⟩ := q
  obtain ⟨i,t,r⟩ := temprano v l
  exact ⟨p,u,i,r,antes (estricto r u) t a⟩

theorem siempre (p : Permanente x) (l : x≤N) : Acepta N x := by
  obtain ⟨j,v⟩ := CodexBRecordFinito.existe p.1 (CodexBEntrada.fuga.mpr (escapa p)) N
  exact ⟨p.1,l,j,v,cabeza p.1 p (estricto v l)⟩

theorem perpetua (h : ∀ N, x≤N → Acepta N x) : Permanente x := by
  refine ⟨(h _ le_rfl).1,?_⟩
  rintro j ⟨z,i,q,e,u⟩
  obtain ⟨p,l,n,a,t⟩ := h (x+CodexBPrecioEnCima.limite x i j) (by omega)
  have b := CodexBPrecioEnCima.acota t q e u
  have v := (limites p l a rfl).1
  omega

end CodexBCabezaRecord

#print axioms CodexBCabezaRecord.traslada
#print axioms CodexBCabezaRecord.antes
#print axioms CodexBCabezaRecord.decrece
#print axioms CodexBCabezaRecord.siempre
#print axioms CodexBCabezaRecord.perpetua

