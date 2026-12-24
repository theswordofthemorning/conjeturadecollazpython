import CodexBAvocetasElMargenDelSalto

/- Codex B · R833 · Avocetas. Un período impar múltiplo de tres en una ventana amplia se divide por tres sin encoger la ventana. Sólo se necesitan las posiciones unidad módulo tres. -/
namespace CodexBAvocetasUnTritoMenosDePeriodo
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

open CodexBAvocetasElMargenDelSalto

def Periodica (f : Fila) (r N M : ℕ) := ∀ i j, Dentro r N i → Dentro r N j →
  i%3≠0 → j%3≠0 → i ≡ j [MOD M] → f i=f j

theorem transporta (u : Nat.Coprime 2 M) (l : Cerca r k w) (a : 0<b) (v : 0<c)
    (h : Entrada k w b ≡ Entrada k w c [MOD M]) :
    Salida w b ≡ Salida w c [MOD 3*M] := by
  have t := h.add_right (2^(k-w))
  rw [suma a l.2.1,suma v l.2.1] at t
  have g : b ≡ c [MOD M] := Nat.ModEq.cancel_left_of_coprime (u.pow_left k).symm t
  have x := (g.mul_left' (3^w)).of_dvd
    (show 3*M∣3^w*M from Nat.mul_dvd_mul (dvd_pow_self _ l.1.ne') (dvd_refl M))
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
  rw [Salida,Salida,Nat.sub_add_cancel (by positivity : 0<3^w*b),
    Nat.sub_add_cancel (by positivity : 0<3^w*c)]
  exact x

theorem unidad_salida (u : 0<w) (a : 0<b) : Salida w b%3≠0 := by
  have l : 3∣3^w*b := dvd_mul_of_dvd_left (dvd_pow_self _ u.ne') _
  have t : 0<3^w*b := by positivity
  unfold Salida
  omega

theorem baja (a : Respeta f) (l : Cerca r k w) (t : 0<M) (u : Nat.Coprime 2 M)
    (z : 3*M≤Z) (h : Periodica f r (talla k Z) (3*M)) :
    Periodica f r (talla k Z) M := by
  intro i j e g m n v
  have o := (show Nat.Coprime 2 3 by decide).mul_right u
  obtain ⟨b,w₁,s⟩ := numero (by omega) o z r k w i l.2.1
  obtain ⟨c,w₂,d⟩ := numero (by omega) o z r k w j l.2.1
  have p := (mayor w₁).2
  have q := (mayor w₂).2
  obtain ⟨i₁,i₂⟩ := espacio l w₁
  obtain ⟨j₁,j₂⟩ := espacio l w₂
  have h₃ : 3∣3*M := dvd_mul_right _ _
  have g₃ : M∣3*M := dvd_mul_left _ _
  have a₁ : Entrada k w b%3≠0 := ne_of_eq_of_ne (s.of_dvd h₃) m
  have a₂ : Entrada k w c%3≠0 := ne_of_eq_of_ne (d.of_dvd h₃) n
  have y := transporta u l p q (((s.of_dvd g₃).trans v).trans (d.of_dvd g₃).symm)
  exact (h _ _ e i₁ m a₁ s.symm).trans ((conserva a p l.2.1).trans
    ((h _ _ i₂ j₂ (unidad_salida l.1 p) (unidad_salida l.1 q) y).trans
      ((conserva a q l.2.1).symm.trans (h _ _ j₁ g a₂ n d))))

theorem quita (a : Respeta f) (l : Cerca r k w) (t : 0<P) (u : Nat.Coprime 2 P)
    (z : 3^i*P≤Z) (h : Periodica f r (talla k Z) (3^i*P)) :
    Periodica f r (talla k Z) P := by
  induction i with
  | zero => simpa only [pow_zero,one_mul] using h
  | succ i ih =>
    rw [pow_succ',mul_assoc] at z h
    exact ih (by omega) (baja a l (by positivity)
      (((by decide : Nat.Coprime 2 3).pow_right i).mul_right u) z h)

end CodexBAvocetasUnTritoMenosDePeriodo
#print axioms CodexBAvocetasUnTritoMenosDePeriodo.transporta
#print axioms CodexBAvocetasUnTritoMenosDePeriodo.unidad_salida
#print axioms CodexBAvocetasUnTritoMenosDePeriodo.baja
#print axioms CodexBAvocetasUnTritoMenosDePeriodo.quita
