import CodexBPoda
import CodexBRecordPrecio

/- Codex B · Una entrada sobrevive exactamente cuando la llegada
   final marca récord estricto de precio, admitida la fecha cero. -/
namespace CodexBPodaRecord
open Salidas Reinicios CodexBArbolCima CodexBTraslado CodexBPesoArbol
open CodexBProyectaArbol CodexBPoda CodexBRecordPrecio
variable {b i j x u t W K : ℕ}

theorem distinto (i w : ℕ) : 2^(i+1)≠3^w := by
  have c : 3^w%2=1 := by
    induction w with
    | zero => decide
    | succ w ih => rw [pow_succ];omega
  rw [pow_succ]
  omega

theorem paso_mayor (x i j : ℕ) : Mayor x (j+1) (i+1) ↔ Mayor (T x) j i := by
  unfold Mayor
  rw [peso,peso]
  have a : ∀ k, 2^(k+1)=2^k*2 := fun _=>pow_succ _ _
  rw [a,a,pow_add,pow_add]
  have p : 0<2*3^(x%2) := by positivity
  conv => rhs;rw [←Nat.mul_lt_mul_right p]
  ring_nf

theorem record (x i : ℕ) : Ligera i x ↔ ∀ j< i, Mayor x j i := by
  induction i generalizing x with
  | zero => simp [Ligera]
  | succ i ih =>
    rw [Ligera,ih]
    have z : Mayor x 0 (i+1) ↔ 2^(i+1)<3^peso (i+1) x := by simp [Mayor,peso]
    constructor
    · rintro ⟨l,g⟩ (_|j) h
      · exact z.mpr (l.lt_of_ne (distinto _ _))
      exact (paso_mayor x i j).mpr (g j (by omega))
    intro f
    exact ⟨(z.mp (f 0 (by omega))).le,fun j h=>(paso_mayor x i j).mp (f _ (by omega))⟩

def Entrada (b i x : ℕ) := 0<x ∧ iterar i x=b+1 ∧ (i=0 ∨ Record x i)

theorem entrada (b i x : ℕ) :
    Entrada b i x ↔ Llega b i x ∧ Ligera i x := by
  rw [record]
  constructor
  · rintro ⟨p,e,rfl|r⟩
    · exact ⟨⟨e,by simp⟩,by simp⟩
    exact ⟨CodexBRecordPrecio.llega p r e,r.2⟩
  rintro ⟨e,g⟩
  exact ⟨pos (fin e),e.1,or_iff_not_imp_left.mpr (fun s=>⟨by omega,g⟩)⟩

theorem solo_records (a : Acota b W) (h : W<K) (p : b<3^(K-W)*t) :
    Llega (b+3^K*t) i u ↔ ∃ x, Entrada b i x ∧ u=x+paso K i x*t := by
  rw [definitivo a h p]
  simp only [entrada,and_assoc]

end CodexBPodaRecord

#print axioms CodexBPodaRecord.entrada
#print axioms CodexBPodaRecord.solo_records
