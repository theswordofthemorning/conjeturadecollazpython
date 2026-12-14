/- Una obstrucción en un índice impar produce otra en (m,576m]. -/
import FamiliaOnce

namespace Ramas
open Banda SaltoTrece

def Entre (c n : Nat) :=
  ∀ m, n<m → m≤576*n → m%2=1 → Parte c m → Une m (2*m)

def mayor (c : Nat) (p q : Afin) : Bool :=
  autorizada c q && (q.1%2 == 0) && (q.2%2 == 1) &&
  (p.1 ≤ q.1) && (p.2 < q.2) && (q.1 ≤ 576*p.1) && (q.2 ≤ 576*p.2)

def triplicar (q : Afin) : Afin := (3*(q.1/2),3*(q.2/2))

def traslado (c : Nat) (p : Afin) : Nat → Afin → Bool
  | 0, q => mayor c p q
  | t+1, q => mayor c p q ||
      (q.1%2 == 0 && q.2%2 == 0 && traslado c p t (triplicar q))

theorem comprobar_mayor {c : Nat} (p : Afin) (v : Nat) (h : Entre c (valor p v)) :
    Acepta (mayor c p) v := by
  intro q _ hq
  simp only [mayor,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hq
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩ := hq
  have h1 := Nat.mul_le_mul_right v he
  have h2 := Nat.mul_le_mul_right v hg
  rw [Nat.mul_assoc] at h2
  have h3 : q.1*v%2=0 := by rw [Nat.mul_mod,hb]; simp
  exact h _ (by unfold valor; omega) (by unfold valor; omega) (by unfold valor; omega)
    (ver_resto c q v ha)

theorem comprobar_traslado {c : Nat} (p : Afin) (v t : Nat) (h : Entre c (valor p v)) :
    Acepta (traslado c p t) v := by
  induction t with
  | zero => exact comprobar_mayor p v h
  | succ t ih =>
    intro q hq hh
    simp only [traslado, Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hh
    rcases hh with he|⟨⟨ha,hb⟩,hc⟩
    · exact comprobar_mayor p v h q hq he
    let k := q.1/2*v+q.2/2
    have hk : 0<k := by unfold k; omega
    have hp : valor q v=2*k := by
      have e : q.1*v=2*(q.1/2*v) := by rw [← Nat.mul_assoc, show 2*(q.1/2)=q.1 by omega]
      unfold valor k
      omega
    have hs : valor (triplicar q) v=3*k := by
      unfold valor triplicar k
      simp only [Nat.mul_assoc,Nat.mul_add]
    have hj := ih (triplicar q) (by unfold triplicar; simp; omega) hc
    rw [hs] at hj
    rw [hp]
    have hu := doble_triple (2*k) (by omega)
    rw [show 3*(2*k)=2*(3*k) by omega] at hu
    exact (doble_triple k hk).encadena (hj.encadena hu.inv)

def Impulso (c a b : Nat) :=
  ∀ v, Entre c (a*v+b) → Une (a*v+b) (2*(a*v+b))

theorem empuje {c a b : Nat} (qs : List Afin)
    (hh : valido (traslado c (a,b) 6) (a,b) (2*a,2*b) qs=true) :
    Impulso c a b := by
  intro v hv
  have he := encadenar _ _ _ _ (comprobar_traslado (a,b) v 6 hv) hh
  simp only [valor,Nat.mul_assoc, ← Nat.mul_add] at he
  exact he

theorem partir_empuje {c a b : Nat} (he : Impulso c (2*a) b)
    (ho : Impulso c (2*a) (b+a)) : Impulso c a b := by
  intro v hv
  rcases ramas_paridad a b v with e|e
  · rw [e] at hv ⊢
    exact he _ hv
  · rw [e] at hv ⊢
    exact ho _ hv

#print axioms empuje
end Ramas
