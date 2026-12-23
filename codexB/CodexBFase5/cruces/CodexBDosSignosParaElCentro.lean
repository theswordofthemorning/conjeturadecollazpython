import CodexBPesosEntreDosUves

/- Codex B · El bloque que cambia el signo puede reservar el mismo
   tiempo real en los dos experimentos, dejando libres los extremos. -/
namespace CodexBDosSignosParaElCentro
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBUnTextoLibre (Texto)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y i j n r b : ℕ}
set_option maxHeartbeats 1250000

def hueco (i j r : ℕ) := 2*(i+j+r+1)
def Signo (x y r b : ℕ) := if b=0 then 2^r*y<x else 2^r*x<y

theorem techo (x d : ℕ) : iterar d x≤2^d*x := by
  induction d generalizing x with
  | zero => simp [iterar]
  | succ d ih =>
    have t : T x≤2*x := by rw [T];split <;> omega
    rw [iterar,pow_succ,mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ t)

theorem pares (h : Texto n x (fun _=>0)) : 2^n*iterar n x=x := by
  induction n with
  | zero => simp [iterar]
  | succ n ih =>
    have v : iterar n x%2=0 := h n (Nat.lt_succ_self _)
    have t : 2*T (iterar n x) = iterar n x := by rw [T,ite_eq_left v];omega
    rw [CodexBVisita.paso,pow_succ,mul_assoc,t]
    exact ih (fun i l=>h i (by omega))

theorem impares (h : Texto n x (fun _=>1)) : peso n x=n := by
  induction n with
  | zero => rw [peso]
  | succ n ih =>
    rw [Cota.sumaPeso,ih (fun i l=>h i (by omega)),show peso 1 (iterar n x) = iterar n x%2 by simp [peso],
      h n (by omega)]

theorem baja (p : 0<x) (h : Texto (hueco i j r) (iterar i x) (fun _=>0)) :
    2^r*iterar (i+hueco i j r+j) x<x := by
  let n := hueco i j r
  let y := iterar n (iterar i x)
  have a : 2^n*y = iterar i x := pares h
  have l : i+r+j<n := by unfold n hueco;omega
  rw [sumar,sumar]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
  calc
    2^i*(2^r*iterar j y) ≤ 2^i*(2^r*(2^j*y)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (techo _ _))
    _ = 2^(i+r+j)*y := by rw [pow_add,pow_add];ring
    _ < 2^n*y := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) l)
      (BasesPadres.positivo _ _ (BasesPadres.positivo _ _ p))
    _ ≤ _ := by rw [a];exact techo x i

theorem sube (p : 0<x) (h : Texto (hueco i j r) (iterar i x) (fun _=>1)) :
    2^r*x < iterar (i+hueco i j r+j) x := by
  let n := hueco i j r
  have t : n≤peso (i+n+j) x := by
    rw [Cota.sumaPeso,Cota.sumaPeso,show peso n (iterar i x)=n from impares h]
    omega
  have g : 2^(i+n+j+r)<3^n := by
    have k : i+n+j+r<3*(i+j+r+1) := by unfold n hueco;omega
    apply lt_trans (Nat.pow_lt_pow_right (by decide : 1<2) k)
    unfold n hueco
    rw [pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(i+n+j))
  rw [←mul_assoc,←pow_add]
  exact (Nat.mul_lt_mul_of_pos_right (g.trans_le (Nat.pow_le_pow_right (by decide) t)) p).trans_le
    (BasesPadres.cota _ _)

theorem elige (p : 0<x) (a : b≤1) (h : Texto (hueco i j r) (iterar i x) (fun _=>b)) :
    Signo x (iterar (i+hueco i j r+j) x) r b := by
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · exact baja p h
  exact sube p h

end CodexBDosSignosParaElCentro
#print axioms CodexBDosSignosParaElCentro.techo
#print axioms CodexBDosSignosParaElCentro.pares
#print axioms CodexBDosSignosParaElCentro.impares
#print axioms CodexBDosSignosParaElCentro.baja
#print axioms CodexBDosSignosParaElCentro.sube
#print axioms CodexBDosSignosParaElCentro.elige
