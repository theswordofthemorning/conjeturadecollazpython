import CodexBDosMinimosAfines

/- Codex B · En un padre sólo se necesitan k y h, el origen y
   las primeras 16+k paridades. Para el visitante se permite
   cualquier paso positivo. -/
namespace CodexBTarjeta
open Salidas Reinicios CodexBMenorAfin CodexBReduccionClasica
open CodexBFormaReducida CodexBFiltroInverso CodexBPendientesImpares
open CodexBPrecioInverso CodexBIdentidad CodexBCincoDescartes
variable {x y a d h B k r s n : ℕ}

def Base (x a : ℕ) := ∀ y B, 0<B → Clasica y B x a → x≤y ∧ a≤B

def prueba (x d h : ℕ) :=
  let w := peso d x+h
  let z := iterar d x
  let a := 2^d*3^h
  decide (x≤z ∧ a≤3^w) && revisa x a (2*w) 0 w z

theorem cambia (p : 0<B) :
    Clasica y B x (2^d*3^h) ↔ Clasica y B (iterar d x) (3^(peso d x+h)) := by
  obtain ⟨i,b,v,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  rw [clasica v ((by decide : Odd (3:ℕ)).pow),identica v,forma,forma,Prod.mk.injEq,
      pow_add]

theorem completa : prueba x d h=true ↔ Base x (2^d*3^h) := by
  let z := iterar d x
  let w := peso d x+h
  let a := 2^d*3^h
  have e : Base x (2^d*3^h) ↔ Domina x a 0 w z := by
    rw [←todas]
    exact ⟨fun f y B p g=>f y B p ((cambia p).mpr g),
      fun f y B p g=>f y B p ((cambia p).mp g)⟩
  rw [e]
  change (decide (x≤z ∧ a≤3^w) && revisa x a (2*w) 0 w z)=true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h=>(exacto h.1).mp h.2,fun h=>⟨by
    simpa [peso] using h 0 z rfl (by simp [peso]),necesaria h _⟩⟩

theorem punto (g : Base x a) (v : 0<B) (p : Clasica y B x a) (n : ℕ) :
    x+a*n≤y+B*n := by
  obtain ⟨l,t⟩ := g y B v p
  exact Nat.add_le_add l (Nat.mul_le_mul_right n t)

theorem descarta (g : Clasica y B x a) (v : 0<y) (l : y<x) (t : B≤a) (n : ℕ) :
    Descarta (x+a*n) (y+B*n) := by
  obtain ⟨D,f⟩ := g
  obtain ⟨i,_,j,_,h⟩ := f n
  exact CodexBCincoDescartes.descarta (by omega)
    (Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right n t)) ⟨j,i,h.symm⟩

theorem padre : prueba x (16+k) (2+h)=true ↔ Base x (589824*2^k*3^h) := by
  rw [completa,show (2:ℕ)^(16+k)*3^(2+h)=589824*2^k*3^h by rw [pow_add,pow_add];ring]

end CodexBTarjeta
#print axioms CodexBTarjeta.cambia
#print axioms CodexBTarjeta.completa
#print axioms CodexBTarjeta.punto
#print axioms CodexBTarjeta.descarta
#print axioms CodexBTarjeta.padre
