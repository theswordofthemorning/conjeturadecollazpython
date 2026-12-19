import FrecuenciaFinita

/-!
  Se cobra una vez cada VALOR que aparece en los dos prefijos.
  Leer de nuevo la misma casilla de un ciclo no da crédito adicional.
-/
namespace Encuentros
open Finset CollatzLocal CollatzLocal.Ceiling IgualdadIdentitaria Raices
variable {a b c d e i j k m n x y z B D H K M N T : ℕ} {S U : Finset ℕ}

def ruta (x k : ℕ) : Finset ℕ := (range (k+1)).image (fun i => camino i x)
def paga (S : Finset ℕ) (y : ℕ) := ∑ b∈S, if b∈ruta y (Lector.largo y) then b else 0
def saldo (S : Finset ℕ) (M a N : ℕ) := ∑ i∈range N, paga S (M*i+a)
def cruce (x k M a N : ℕ) := saldo (ruta x k) M a N

theorem esta : b∈ruta x k ↔ ∃ i≤k, collatz^[i] x=b := by
  simp only [ruta,mem_image,mem_range,Nat.lt_succ_iff,reloj]

theorem parcial (h : S⊆U) (y : ℕ) : paga S y≤paga U y :=
  sum_le_sum_of_subset h

theorem extiende (h : S⊆U) (M a N : ℕ) : saldo S M a N≤saldo U M a N :=
  sum_le_sum fun _ _ => parcial h _

theorem lee (hb : 0<b) (hv : Longitud.Entra 10.42819 b b y) :
    b∈ruta y (Lector.largo y) := by
  obtain ⟨i,hi,ht⟩ := hv
  exact esta.mpr ⟨i,ht.trans (Longitud.reloj_largo hb (hi.start le_rfl)),hi.1⟩

theorem partida (h : b∈ruta x k) : ∃ i≤k, camino i x=b := by
  simp_rw [reloj]
  exact esta.mp h

theorem encierra (hv : ∀ i : ℕ, collatz^[i] x≤B) : ruta x k⊆range (B+1) := by
  intro b hb
  obtain ⟨i,_,he⟩ := esta.mp hb
  exact mem_range.mpr (Nat.lt_succ_of_le (he.symm.trans_le (hv _)))

theorem acotado (h : Futuro.repite x) : ∃ C, ∀ k M a N, cruce x k M a N≤C*N := by
  obtain ⟨B,hB⟩ := Futuro.tope h
  refine ⟨∑ b∈range (B+1),b,fun k M a N => (extiende (encierra (k:=k) hB) _ _ _).trans ?_⟩
  unfold saldo
  refine le_trans (b:=∑ _∈range N, ∑ b∈range (B+1),b) (sum_le_sum fun i _ => ?_) ?_
  · apply sum_le_sum
    intro b hb
    split <;> omega
  rw [sum_const,card_range,smul_eq_mul,Nat.mul_comm]

#print axioms esta
#print axioms extiende
#print axioms lee
#print axioms acotado
end Encuentros
