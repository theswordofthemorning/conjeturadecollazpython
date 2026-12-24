import CodexBAvocetasLosDosRelojesFinales

/- Codex B · R816 · Avocetas. El denominador F del error satisface 2^K ≤ 64 F^4. A peso fijo hay otras dos cotas útiles. -/
namespace CodexBAvocetasDenominadorDelError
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

open CodexBAvocetasUmbral (crece)
open CodexBAvocetasCorte (sube)

def F (K w x : ℕ) := 2^peso K x*(9*3^w)

theorem positivo_F (K w x : ℕ) : 0 < F K w x := by unfold F;positivity

theorem pequeno (h : Caso K w x p q r s t) : x≤64*Q K w x := by
  have b := (posicion h.origen.1.2.1 h.origen.1.2.2.1).2
  have r := sube 4 (iterar K x+Q K w x*p)
  rw [primera_corta h] at r
  have k : p≤3 := by rcases h.orden with a|a <;> exact a.1
  have := Nat.mul_le_mul_left (Q K w x) k
  norm_num at r
  omega

theorem reloj (h : Caso K w x p q r s t) : 2^K≤64*6^peso K x*F K w x := by
  have l := positivo h.origen.1.2.1 K
  calc
    2^K ≤ 2^K*iterar K x := Nat.le_mul_of_pos_right _ l
    _ ≤ 4^peso K x*x := crece ..
    _ ≤ 4^peso K x*(64*Q K w x) := Nat.mul_le_mul_left _ (pequeno h)
    _ = _ := by
      rw [cambio,F,show (4:ℕ)=2*2 by decide,show (6:ℕ)=2*3 by decide,mul_pow,mul_pow]
      ring

theorem por_peso (h : Caso K w x p q r s t) :
    let a := peso (K+4) (rama K w x p)
    2^a≤2*F K w x ∧ 2^K≤64*6^a*F K w x := by
  have v := extremos K w x p
  refine ⟨?_,(reloj h).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) v.1)))⟩
  apply le_trans (Nat.pow_le_pow_right (by decide : 0<2) v.2)
  have g : 0<3^w := by positivity
  rw [pow_add,F]
  calc
    _ ≤ 2^peso K x * (2*(9*3^w)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem uniforme (h : Caso K w x p q r s t) : 2^K≤64*(F K w x)^4 := by
  have m : 6^peso K x≤F K w x^3 := by
    apply le_trans (Nat.pow_le_pow_left (show 6≤2^3 by decide) (peso K x))
    rw [←pow_mul,mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by positivity)) 3
  calc
    _ ≤ _ := reloj h
    _ ≤ 64*(F K w x)^3*F K w x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ m)
    _ = _ := by ring

theorem escala (K w x : ℕ) : 2^(K+4-peso K x)*F K w x=16*ancho K w := by
  have := pocos K x
  rw [F,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega),ancho]
  ring

end CodexBAvocetasDenominadorDelError
#print axioms CodexBAvocetasDenominadorDelError.positivo_F
#print axioms CodexBAvocetasDenominadorDelError.pequeno
#print axioms CodexBAvocetasDenominadorDelError.reloj
#print axioms CodexBAvocetasDenominadorDelError.por_peso
#print axioms CodexBAvocetasDenominadorDelError.uniforme
#print axioms CodexBAvocetasDenominadorDelError.escala
