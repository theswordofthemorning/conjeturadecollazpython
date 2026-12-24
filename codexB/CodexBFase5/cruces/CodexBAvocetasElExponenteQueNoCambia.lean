import CodexBAvocetasDosCotasParaElExponente

/- Codex B · R828 · Avocetas. El exponente w más el peso de los K pasos más dos se conserva al quitar una fecha común. Para cualquier origen acota su ancho y queda acotado por él. -/
namespace CodexBAvocetasElExponenteQueNoCambia
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasLosTresOrigenes (Origen temprana)
open CodexBAvocetasLosTresPesosDelFiltro (tramo mismo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasContraccion (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasLosDosRelojesFinales
open CodexBAvocetasCuatroEnProgresion (Cuatro)
variable {K w x p q r s t : ℕ}

open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasDenominadorDelError (pequeno)
open CodexBAvocetasUmbral (crece)
open CodexBAvocetasElPesoDeLasDosParejas (limite)

def E (K w x : ℕ) := w+peso K x+2

theorem conserva (K w x : ℕ) : E (K+1) w x=E K (w+x%2) (T x) := by
  rw [E,E,peso]
  omega

theorem tope (a : Destino K w x) : E K w x≤3*K+11 := by
  have := limite a.2.1 a.2.2.1 a.2.2.2
  have := pocos K x
  unfold E
  omega

theorem altura (a : Origen K w x) : K≤4*E K w x+2 := by
  rcases Nat.eq_zero_or_pos K with rfl|k
  · omega
  obtain ⟨p,q,r,s,t,h⟩ := orienta k a
  have u := positivo a.1.2.1 K
  have z := (Nat.le_mul_of_pos_right (2^K) u).trans (crece K x)
  have b : peso K x+2≤E K w x := by unfold E;omega
  have g : 2^K*16≤2^(4*E K w x+2)*16 := by
    calc
      2^K*16 ≤ (4^peso K x*x)*16 := Nat.mul_le_mul_right _ z
      _ = 4^(peso K x+2)*x := by ring
      _ ≤ 4^(E K w x)*(64*4^(E K w x)) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) b)
        ((pequeno h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 3≤4 by decide) _)))
      _ = _ := by rw [show (4:ℕ)^(E K w x)=2^(2*E K w x) by rw [pow_mul];rfl];ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_mul_le_mul_right g (by decide))

theorem raiz (a : Destino K w x) : ∃ k≤K, ∃ v y, Origen k v y ∧ E k v y=E K w x := by
  induction K generalizing w x with
  | zero => exact ⟨0,le_rfl,_,_,⟨a,Or.inl rfl⟩,rfl⟩
  | succ K ih =>
    by_cases h : Destino K (w+x%2) (T x)
    · obtain ⟨k,l,v,y,r,e⟩ := ih h
      exact ⟨k,by omega,v,y,r,e.trans (conserva ..).symm⟩
    exact ⟨K+1,le_rfl,_,_,⟨a,Or.inr h⟩,rfl⟩

end CodexBAvocetasElExponenteQueNoCambia
#print axioms CodexBAvocetasElExponenteQueNoCambia.conserva
#print axioms CodexBAvocetasElExponenteQueNoCambia.tope
#print axioms CodexBAvocetasElExponenteQueNoCambia.altura
#print axioms CodexBAvocetasElExponenteQueNoCambia.raiz
