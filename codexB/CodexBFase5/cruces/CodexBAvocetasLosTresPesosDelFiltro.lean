import CodexBAvocetasEliminarLaEntrada

/- Codex B · R783 · Avocetas. Durante K pasos todas las entradas tienen la misma paridad. Las diferencias de peso sólo pueden acumularse en los últimos cuatro pasos. -/
namespace CodexBAvocetasLosTresPesosDelFiltro
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {K t : ℕ}

theorem tramo {a b : ℕ} (l : a≤b) (y : ℕ) :
    peso a y≤peso b y ∧ peso b y≤peso a y+(b-a) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Cota.sumaPeso]
  have := pocos k (iterar a y)
  omega

theorem mismo (l : t≤K) (x w p : ℕ) :
    peso t (x+ancho K w*p)=peso t x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show ancho (t+k) w*p=2^t*(2^k*9*3^w*p) by unfold ancho;ring,(alzar ..).2]

theorem limites (l : t≤K+4) (x w p q : ℕ) :
    let a := peso (K+4) (x+ancho K w*p)
    let v := peso t (x+ancho K w*q)
    a-max 4 (K+4-t)≤v ∧ v≤min t (a+(t-K)) := by
  dsimp only
  have d := pocos t (x+ancho K w*q)
  rcases le_total t K with b|b
  · have e := tramo l (x+ancho K w*p)
    rw [mismo b] at e d ⊢
    omega
  have e := tramo (by omega : K≤K+4) (x+ancho K w*p)
  have f := tramo b (x+ancho K w*q)
  rw [mismo le_rfl] at e f
  omega

end CodexBAvocetasLosTresPesosDelFiltro
#print axioms CodexBAvocetasLosTresPesosDelFiltro.tramo
#print axioms CodexBAvocetasLosTresPesosDelFiltro.mismo
#print axioms CodexBAvocetasLosTresPesosDelFiltro.limites
