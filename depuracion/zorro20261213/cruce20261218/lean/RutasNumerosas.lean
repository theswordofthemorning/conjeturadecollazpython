import TiemposIguales

/-!
  El recuento de llegadas rápidas a uno proporciona ahora rutas
  hacia receptores desde toda clase de dígito dos, con tiempos comunes.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}

def Grupo (F A : Finset ℕ) (u r e : ℕ) :=
  ∀ x∈A, Banda u x r e (2^19000) ∧ Routed F 2400 9591 436430 x

theorem rutas (hv : Etiquetas v) (hu : u%3=2)
    (h : Deficit F 2400 8434 417321 111279984) :
    ∃ r≤420000, ∃ e, ∃ S : Finset ℕ, 2^16999 ≤ S.card ∧ Grupo F S u r e := by
  obtain ⟨S,hS,ht⟩ := hojas hv hu
  have he : 2^17000*((420000+1)*(2*420000+19000+1)) < 2^17040 := by decide +kernel
  obtain ⟨r,hr,e,A,hA,ha⟩ := fija hS (he.trans_le ht)
  let U := {x∈A | Routed F 2400 9591 436430 x}
  have hd : A.card ≤ U.card + bad F 2400 9591 436430 2 := descarte ha (by decide +kernel)
  have hb := Nat.add_le_add_left (fallos h) U.card
  have hp := hA.trans (hd.trans hb)
  have hl : 2^16999 + 2^16981 ≤ 2^17000 := by decide +kernel
  refine ⟨r,hr,e,U,Nat.le_of_add_le_add_right (hl.trans hp),?_⟩
  intro x hx
  exact ⟨ha x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

#print axioms rutas
end
end Ratón.Tronco
