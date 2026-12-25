import CodexBAvocetasElPlazoDelOrigenSeQuedaYElDelSocioCrece

/- Codex B · R2115 · Avocetas. Dos tablas de dígitos hexadecimales
de menor a mayor posición. Con cinco tritos se consume uno y se
compensa su coste con una función de los cuatro tritos siguientes.
Se verifican los 243 restos, incluyendo las posiciones sin uso. -/
namespace CodexBAvocetasCincoTritosGobiernanElPasoInverso
open Salidas (iterar)
open Reinicios (peso alzar)

set_option maxHeartbeats 8000000

def valor (z : ℕ) := 0xa0800060060740430480470050290630150070610220590560320080720140170400330260540240 / 16^(z%81) % 16
def elige (r : ℕ) := 0x140320120140320140140320120140520340140320320140520120160320140160320320140320120140320120140320140140320120160520120140320320140520120160520140160320320140320120140320120140320120140320120160520340140320320140320120160520140140320120140320120 / 16^r % 16
def previo (r : ℕ) := (2^elige r*r-1)/3

theorem tabla : ∀i : Fin 243, let r := i.val
    valor r≤10 ∧ (r%3≠0 →
      0 < elige r ∧ elige r≤6 ∧ previo r%3≠0 ∧
      iterar (elige r) (previo r)=r ∧ peso (elige r) (previo r)=1 ∧
      2*elige r+valor (previo r)≤5+valor r) := by
  decide +kernel

theorem mismo (r t : ℕ) : valor (r+81*t)=valor r := by
  rw [valor,Nat.add_mul_mod_self_left,valor]

theorem tope (z : ℕ) : valor z≤10 := by
  have h := (tabla ⟨z%243,Nat.mod_lt _ (by decide)⟩).1
  change valor (z%243)≤10 at h
  rwa [valor,Nat.mod_mod_of_dvd _ (by decide : 81∣243)] at h

theorem movimiento {z : ℕ} (p : z%3≠0) :
    ∃a≤6,∃c, c%3≠0 ∧ iterar a c=z ∧ peso a c=1 ∧
      2*a+valor c≤5+valor z := by
  let r := z%243
  let t := z/243
  have e : r+243*t=z := Nat.mod_add_div z 243
  have u : r%3≠0 := by omega
  obtain ⟨_,l,v,g,w,b⟩ := (tabla ⟨r,Nat.mod_lt _ (by decide)⟩).2 u
  refine ⟨elige r,l,previo r+2^elige r*(81*t),?_,?_,?_,?_⟩
  · rw [mul_left_comm]
    change previo r%3≠0 at v
    omega
  · rw [(alzar ..).1,g,w]
    change r+3^1*(81*t)=z
    omega
  · rw [(alzar ..).2,w]
  · have f : valor z=valor r := by
      conv => lhs; rw [←e,show 243*t=81*(3*t) by omega,mismo]
    rw [mul_left_comm (2^elige r),mismo,f]
    exact b

end CodexBAvocetasCincoTritosGobiernanElPasoInverso
#print axioms CodexBAvocetasCincoTritosGobiernanElPasoInverso.tabla
#print axioms CodexBAvocetasCincoTritosGobiernanElPasoInverso.mismo
#print axioms CodexBAvocetasCincoTritosGobiernanElPasoInverso.tope
#print axioms CodexBAvocetasCincoTritosGobiernanElPasoInverso.movimiento
