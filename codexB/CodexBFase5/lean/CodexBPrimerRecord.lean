import CodexBEsperaPrecio

/- Codex B · La búsqueda del primer factor mayor que C es finita.
   Si la búsqueda falla ya se detectó una repetición de T. -/
namespace CodexBPrimerRecord
open Salidas Reinicios CodexBEsperaPrecio CodexBRecordPrecio
open CodexBEntrada
variable {x C r i j n : ℕ}

def Primero (x C j : ℕ) :=
  2^j*C<3^peso j x ∧ ∀ i<j, 3^peso i x≤2^i*C

theorem minimo (q : 0<C) (h : Primero x C j) : Record x j := by
  have m := h.1
  refine ⟨?_,?_⟩
  · by_contra! g
    rw [show j=0 by omega] at m
    simp [peso] at m
    omega
  intro i l
  exact (Nat.mul_le_mul_left (2^j) (h.2 i l)).trans_lt (by
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left m (by positivity))

theorem sin_repetir (p : 0<x) (q : 0<C) (h : Primero x C j) :
    SinRepetir x j := by
  have l := BasesPadres.positivo j x p
  exact distintos (llega p (minimo q h)
    (b:=iterar j x-1) (by omega))

theorem antes (p : 0<x) (q : 0<C) (h : Primero x C j) (v : C*x≤r^5) :
    j≤2*(C*x)*r := by
  by_contra! g
  obtain ⟨i,l,k,t,e⟩ := CodexBEsperaPrecio.repite p q v
    (fun i a=>h.2 _ (a.trans_lt g))
  exact sin_repetir p q h i (by omega) k t e

theorem finito (p : 0<x) (q : 0<C) (v : C*x≤r^5) :
    (∃ i, 2^i*C<3^peso i x) ↔ ∃ j≤2*(C*x)*r, Primero x C j := by
  classical
  constructor
  · intro h
    have f : Primero x C (Nat.find h) :=
      ⟨Nat.find_spec h,fun i a=>le_of_not_gt (Nat.find_min h a)⟩
    exact ⟨_,antes p q f v,f⟩
  rintro ⟨j,_,g,_⟩
  exact ⟨j,g⟩

theorem no_hay (p : 0<x) (q : 0<C) (v : C*x≤r^5) (h : Bajo x C (2*(C*x)*r)) :
    (∀ j, 3^peso j x≤2^j*C) ∧ Repite x := by
  refine ⟨?_,?_⟩
  · intro j
    by_contra! g
    obtain ⟨i,l,f⟩ := (finito p q v).mp ⟨j,g⟩
    exact f.1.not_ge (h i l)
  obtain ⟨i,_,j,t,e⟩ := CodexBEsperaPrecio.repite p q v h
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le t
  refine ⟨j,k,?_⟩
  rw [←sumar,show j+(k+1)=i by omega,e]

end CodexBPrimerRecord

#print axioms CodexBPrimerRecord.antes
#print axioms CodexBPrimerRecord.finito
#print axioms CodexBPrimerRecord.no_hay
