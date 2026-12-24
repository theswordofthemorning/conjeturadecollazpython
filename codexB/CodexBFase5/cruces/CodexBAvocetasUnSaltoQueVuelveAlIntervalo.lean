import CodexBAvocetasLaPreguntaDeUnSoloExponente

/- Codex B · R831 · Avocetas. Un bloque de pares seguido de impares produce una pendiente próxima a uno. El salto conserva la clase y añade al menos un factor tres a las diferencias. -/
namespace CodexBAvocetasUnSaltoQueVuelveAlIntervalo
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasColumnas (Respeta Invariantes Distingue)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasEliminacion (Tabla lee)
open CodexBAvocetasCuatroPorImpar (ceros)
open CodexBLasCuatroEscalasDelPuente (variable_grande)
open CodexBLosDosExtremosDeLaDireccion (resto coinciden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Entrada (k w b : ℕ) := 2^(k-w)*(2^w*b-1)
def Salida (w b : ℕ) := 3^w*b-1

variable {b k w r : ℕ} {f : Fila}

theorem impares (h : 0<b) (w : ℕ) : iterar w (2^w*b-1)=3^w*b-1 := by
  induction w generalizing b with
  | zero => rw [iterar,pow_zero,pow_zero]
  | succ w ih =>
    have p : 0<2^w*b := by positivity
    have g : T (2^(w+1)*b-1)=2^w*(3*b)-1 := by
      rw [pow_succ',mul_assoc,mul_left_comm (2^w) 3 b,T]
      split <;> omega
    rw [iterar,g,ih (by positivity),pow_succ,mul_assoc]

theorem salto (h : 0<b) (l : w≤k) :
    iterar k (Entrada k w b)=Salida w b := by
  unfold Entrada Salida
  have t := (ceros (k-w) (2^w*b-1)).1
  have z := Salidas.sumar (k-w) w (2^(k-w)*(2^w*b-1))
  rw [Nat.sub_add_cancel l,t,impares h] at z
  exact z

theorem conserva (a : Respeta f) (h : 0<b) (l : w≤k) :
    f (Entrada k w b)=f (Salida w b) :=
  a ((CodexBIdentidad.shortcut ..).mpr ⟨k,0,by rw [salto h l,iterar]⟩)

theorem suma (h : 0<b) (l : w≤k) : Entrada k w b+2^(k-w)=2^k*b := by
  rw [Entrada,←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by positivity : 0<2^w*b),
    ←mul_assoc,←pow_add,Nat.sub_add_cancel l]

def Cerca (r k w : ℕ) :=
  0<w ∧ w≤k ∧ 3^w≤2^k ∧ 2^k*(4*r+2)≤3^w*(4*r+3)

theorem existe (r : ℕ) : ∃ k w, Cerca r k w := by
  obtain ⟨k,l,w,t,u⟩ := variable_grande (U:=4*r+2) (by omega) 1
  refine ⟨k,w,?_,?_,t,u⟩
  · have a : 2≤2^k := Nat.pow_le_pow_right (by decide : 0<2) l
    have b := Nat.mul_le_mul_right (4*r+2) a
    by_contra! z
    rw [show w=0 by omega,pow_zero,one_mul] at u
    omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by decide) _).trans t)

end CodexBAvocetasUnSaltoQueVuelveAlIntervalo
#print axioms CodexBAvocetasUnSaltoQueVuelveAlIntervalo.impares
#print axioms CodexBAvocetasUnSaltoQueVuelveAlIntervalo.salto
#print axioms CodexBAvocetasUnSaltoQueVuelveAlIntervalo.conserva
#print axioms CodexBAvocetasUnSaltoQueVuelveAlIntervalo.suma
#print axioms CodexBAvocetasUnSaltoQueVuelveAlIntervalo.existe
