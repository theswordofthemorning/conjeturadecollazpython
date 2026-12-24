import CodexBAvocetasDeLaLlegadaAlTablero

/- Codex B · R827 · Avocetas. Por exponente e basta probar hasta 4e más dos pasos. Recíprocamente, la ventana K sólo puede ver exponentes con 3^e a lo sumo 2^(K+5). -/
namespace CodexBAvocetasDosCotasParaElExponente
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

open CodexBAvocetasCuandoCoincidenLasPendientes (Igual Local datos limites desfase reduce)
variable {y v m : ℕ}

open CodexBAvocetasDosPosibilidadesLocales (Opciones clasifica segunda)
variable {e : ℕ}

open CodexBAvocetasUnViajeroPorExponente (objetivo prefijo viajero Llega necesario)

open CodexBAvocetasDemora (baja)
open CodexBAvocetasCorte (sube)
open CodexBAvocetasUmbral (crece)

theorem limites_viajero (b : 2≤e) : 3^e≤16*viajero e ∧ viajero e≤64*3^e := by
  have a := baja 4 (objetivo e+3^e*prefijo e)
  have c := sube 4 (objetivo e+3^e*prefijo e)
  change _≤2^4*viajero e at a
  change viajero e≤2^4*_ at c
  have z := Nat.pow_le_pow_right (show 0<3 by decide) b
  unfold objetivo prefijo at a c
  split_ifs at a c <;> norm_num at a c z <;> omega

theorem alto (h : Llega e K) : 3^e≤2^(K+5) := by
  have b : 2≤e := by have := h.2;omega
  have u := baja K (viajero e)
  rw [h.1] at u
  apply le_trans (limites_viajero b).1
  apply le_trans (Nat.mul_le_mul_left _ u)
  rw [pow_add,objetivo]
  split <;> omega

theorem bajo (h : Llega e K) : K≤4*e+2 := by
  have t := h.2
  have b : 2≤e := by omega
  have a := crece K (viajero e)
  rw [h.1] at a
  have z : 0 < objetivo e := by unfold objetivo;split <;> decide
  have g : 2^K*16≤2^(4*e+2)*16 := by
    calc
      2^K*16 ≤ (4^peso K (viajero e)*viajero e)*16 :=
        Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ z).trans a)
      _ = 4^(peso K (viajero e)+2)*viajero e := by ring
      _ ≤ 4^e*(64*4^e) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) t)
        ((limites_viajero b).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)))
      _ = 2^(4*e+2)*16 := by rw [show (4:ℕ)^e=2^(2*e) by rw [pow_mul];rfl];ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_of_mul_le_mul_right g (by decide))

theorem acotado (h : Llega e K) : e≤K+5 := by
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by decide) e).trans (alto h))

end CodexBAvocetasDosCotasParaElExponente
#print axioms CodexBAvocetasDosCotasParaElExponente.limites_viajero
#print axioms CodexBAvocetasDosCotasParaElExponente.alto
#print axioms CodexBAvocetasDosCotasParaElExponente.bajo
#print axioms CodexBAvocetasDosCotasParaElExponente.acotado
