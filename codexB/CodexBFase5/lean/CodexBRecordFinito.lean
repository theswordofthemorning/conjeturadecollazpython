import CodexBTresReglas

/- Codex B · Primer cruce de lambda_j(x)*x sobre N.
   El tamaño del récord queda acotado sin elegir una cola alta. -/
namespace CodexBRecordFinito
open Salidas Reinicios CodexBRecordPrecio CodexBEntrada CodexBImparesDistintos
open CodexBFranja CodexBEsperaPrecio CodexBPrecioSexto CodexBPesoArbol
variable {x N D j k : ℕ}

def Cruce (x N j : ℕ) :=
  2^j*N<3^peso j x*x ∧ ∀ i<j, 3^peso i x*x≤2^i*N

theorem existe (p : 0<x) (r : ¬Repite x) (N : ℕ) : ∃ j, Cruce x N j := by
  have h : ∃ j, 2^j*N<3^peso j x*x := by
    by_contra! w
    obtain ⟨i,_,j,l,e⟩ := CodexBEsperaPrecio.repite p (by omega : 0<N+1)
      (r:=(N+1)*x) (Nat.le_self_pow (by decide) _)
      (fun j _=>(Nat.le_mul_of_pos_right _ p).trans
        ((w j).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))))
    exact l.ne (fuga.mp r e)
  exact ⟨Nat.find h,Nat.find_spec h,fun _ l=>le_of_not_gt (Nat.find_min h l)⟩

theorem estricto (h : Cruce x N j) (l : x≤N) : Record x j := by
  have a := h.1
  refine ⟨?_,?_⟩
  · by_contra! q
    rw [show j=0 by omega] at a
    simp [peso] at a
    omega
  intro i m
  unfold Mayor
  apply Nat.lt_of_mul_lt_mul_right (a:=x)
  rw [mul_assoc,mul_assoc]
  exact (Nat.mul_le_mul_left _ (h.2 i m)).trans_lt
    (by rw [mul_left_comm];exact Nat.mul_lt_mul_of_pos_left a (by positivity))

theorem salto (h : Cruce x N j) (l : x≤N) :
    2*(3^peso j x*x)≤2^j*(3*N) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (estricto h l).1.ne'
  have g : peso (i+1) x≤peso i x+1 := by rw [peso_uno];omega
  calc
    _ ≤ 2*(3^(peso i x+1)*x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) g))
    _ = 6*(3^peso i x*x) := by rw [pow_succ];ring
    _ ≤ 6*(2^i*N) := Nat.mul_le_mul_left _ (h.2 i (by omega))
    _ = 2^(i+1)*(3*N) := by rw [pow_succ];ring

theorem limites (p : 0<x) (l : x≤N) (h : Cruce x N j) (e : iterar j x=D) :
    N<D ∧ 64*D^5≤12*(3*N)^6 := by
  have f : N<D := by
    have t := h.1.trans_le (BasesPadres.cota j x)
    rw [e] at t
    exact Nat.lt_of_mul_lt_mul_left t
  have u := llega p (estricto h l) (show iterar j x=D-1+1 by omega)
  have d : Distintos x j := fun a g b m _=>distintos u a g.le b m
  have r := (Cota.tope j x).trans (profundidad u)
  have w := universal p d
  rw [e] at w
  refine ⟨f,?_⟩
  have pd : 0<D := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2^j)^6*D)
  calc
    _ = 2^6*(2^j*D)^6 := by ring
    _ ≤ 2^6*((1+12*peso j x)*(3^peso j x*x)^6) := Nat.mul_le_mul_left _ w
    _ = (1+12*peso j x)*(2*(3^peso j x*x))^6 := by ring
    _ ≤ 12*D*(2^j*(3*N))^6 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (salto h l) _)
    _ = _ := by ring

theorem banda (k : ℕ) (g : 4≤k) : 12*(3*2^k)^6 < 64*(3^k)^5 := by
  induction k, g using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    calc
      _ = 64*(12*(3*2^k)^6) := by rw [pow_succ 2 k];ring
      _ < 64*(64*(3^k)^5) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 243*(64*(3^k)^5) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [pow_succ 3 k];ring

theorem franja (p : 0<x) (l : x≤2^k) (h : Cruce x (2^k) j) (g : 4≤k) :
    2^k< iterar j x ∧ iterar j x<3^k := by
  obtain ⟨a,r⟩ := limites p l h rfl
  refine ⟨a,?_⟩
  by_contra! f
  exact (r.trans_lt (banda k g)).not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f _))

end CodexBRecordFinito

#print axioms CodexBRecordFinito.existe
#print axioms CodexBRecordFinito.estricto
#print axioms CodexBRecordFinito.limites
#print axioms CodexBRecordFinito.franja

