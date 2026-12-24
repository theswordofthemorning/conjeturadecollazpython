import CodexBAvocetasUnSaltoQueVuelveAlIntervalo

/- Codex B · R832 · Avocetas. Se pueden colocar entrada y salida del salto en la misma ventana y elegir la entrada en cualquier resto de un módulo impar. -/
namespace CodexBAvocetasElMargenDelSalto
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasColumnas (Respeta Invariantes Distingue)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasEliminacion (Tabla lee)
open CodexBAvocetasCuatroPorImpar (ceros)
open CodexBLasCuatroEscalasDelPuente (variable_grande)
open CodexBLosDosExtremosDeLaDireccion (resto coinciden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasUnSaltoQueVuelveAlIntervalo
variable {r k w b c Z N M P i j : ℕ} {f : Fila}

def Dentro (r N i : ℕ) := N*r ≤ i ∧ i < N*(r+1)
def Margen (r Z b : ℕ) := (4*r+3)*Z≤b ∧ b<(4*r+4)*Z
def talla (k Z : ℕ) := 4*2^k*Z

theorem mayor (h : Margen r Z b) : 0<Z ∧ 0<b := by
  unfold Margen at h
  rw [add_mul,add_mul] at h
  omega

theorem espacio (l : Cerca r k w) (h : Margen r Z b) :
    Dentro r (talla k Z) (Entrada k w b) ∧ Dentro r (talla k Z) (Salida w b) := by
  have a := (mayor h).1
  have u := suma (mayor h).2 l.2.1
  have v : Salida w b+1=3^w*b := by
    have := (mayor h).2
    exact Nat.sub_add_cancel (by positivity : 0<3^w*b)
  have e := Nat.mul_le_mul_left (2^k) h.1
  have g := Nat.mul_lt_mul_of_pos_left h.2 (show 0<2^k by positivity)
  have i := Nat.mul_le_mul_right b l.2.2.1
  have j : 2^k*(4*r+2)*Z≤3^w*b := (Nat.mul_le_mul_right Z l.2.2.2).trans (by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h.1)
  have z : 2^(k-w)≤2^k*Z := (Nat.pow_le_pow_right (by decide) (Nat.sub_le k w)).trans
    (Nat.le_mul_of_pos_right _ a)
  have t : 0<2^k*Z := by positivity
  unfold Dentro talla
  ring_nf at e g j u v i z t ⊢
  have : 0<2^(k-w) := by positivity
  omega

theorem numero (g : 1<M) (d : Nat.Coprime 2 M) (l : M≤Z)
    (r k w i : ℕ) (a : w≤k) :
    ∃ b, Margen r Z b ∧ Entrada k w b ≡ i [MOD M] := by
  obtain ⟨u,_,v⟩ := Nat.exists_mul_mod_eq_one_of_coprime (d.pow_left k) g
  obtain ⟨t,p,q⟩ := resto (by omega : 0<M) (u*(i+2^(k-w))) ((4*r+3)*Z)
  let b := (4*r+3)*Z+t
  have h : Margen r Z b := by
    unfold Margen b
    rw [add_mul,add_mul]
    omega
  have e : 2^k*u ≡ 1 [MOD M] := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt g]
    exact v
  have x : b ≡ u*(i+2^(k-w)) [MOD M] := q
  refine ⟨b,h,Nat.ModEq.add_right_cancel (Nat.ModEq.refl (2^(k-w))) ?_⟩
  rw [suma (mayor h).2 a]
  apply (x.mul_left (2^k)).trans
  rw [←mul_assoc]
  simpa only [one_mul] using e.mul_right (i+2^(k-w))

end CodexBAvocetasElMargenDelSalto
#print axioms CodexBAvocetasElMargenDelSalto.mayor
#print axioms CodexBAvocetasElMargenDelSalto.espacio
#print axioms CodexBAvocetasElMargenDelSalto.numero
