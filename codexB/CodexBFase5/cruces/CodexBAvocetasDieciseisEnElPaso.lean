import CodexBAvocetasEstadoComunAcotado

/- Codex B · R823 · Avocetas. Bajo coincidencia de pendientes basta reducir el paso Q módulo dieciséis. Sus cuatro residuos se eligen con el exponente módulo cuatro. -/
namespace CodexBAvocetasDieciseisEnElPaso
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

theorem avance (h : m≤4) (y v r k : ℕ) :
    iterar (4-m) (y+(v+16*k)*r)=iterar (4-m) (y+v*r)+
      2^m*3^peso (4-m) (y+v*r)*r*k ∧
    peso (4-m) (y+(v+16*k)*r)=peso (4-m) (y+v*r) := by
  have b : 16=2^(4-m)*2^m := by rw [←pow_add,Nat.sub_add_cancel h];decide
  rw [show y+(v+16*k)*r=y+v*r+2^(4-m)*(2^m*r*k) by rw [b];ring,
      (alzar ..).1,(alzar ..).2]
  exact ⟨by ring,rfl⟩

theorem cambia (h : m≤1) (y v r s k : ℕ) :
    Local y (v+16*k) r s m ↔ Local y v r s m := by
  obtain ⟨a,b⟩ := avance (by decide : 0≤4) y v r k
  obtain ⟨c,d⟩ := avance (by omega : m≤4) y v s k
  simp only [tsub_zero,pow_zero,one_mul] at a b
  rw [Local,Local,a,b,c,d]
  constructor
  · rintro ⟨u,e⟩
    rw [e] at u
    exact ⟨Nat.add_right_cancel u,e⟩
  rintro ⟨u,e⟩
  exact ⟨by rw [u,e],e⟩

theorem quita (h : m≤1) (y v r s : ℕ) :
    Local y v r s m ↔ Local y (v%16) r s m := by
  have a := cambia h y (v%16) r s (v/16)
  rwa [Nat.mod_add_div] at a

theorem vuelta (e : ℕ) : 3^e%16=3^(e%4)%16 := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases t : e<4
    · interval_cases e <;> decide
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤e by omega)
    rw [pow_add,Nat.mul_mod,ih b (by omega),show (4+b)%4=b%4 by omega]
    have : b%4<4 := by omega
    generalize b%4=k at *
    interval_cases k <;> decide

end CodexBAvocetasDieciseisEnElPaso
#print axioms CodexBAvocetasDieciseisEnElPaso.avance
#print axioms CodexBAvocetasDieciseisEnElPaso.cambia
#print axioms CodexBAvocetasDieciseisEnElPaso.quita
#print axioms CodexBAvocetasDieciseisEnElPaso.vuelta
