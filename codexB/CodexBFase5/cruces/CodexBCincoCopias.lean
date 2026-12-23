import CodexBCausasDeDescarte

/- Codex B · Las cinco clases módulo nueve contienen las mismas
   1360 cabeceras binarias. Se puede cambiar la clase de un viajero
   sin salir del árbol si se conserva su cabecera. -/
namespace CodexBCincoCopias
open Salidas (iterar T)
open Reinicios CodexBArranque QuinceMenos
open CodexBNudoDeV (En)
variable {r s i x y g : ℕ}

def Valida (i : ℕ) := i=0 ∨ i=1 ∨ i=3 ∨ i=6 ∨ i=7
instance (i : ℕ) : Decidable (Valida i) := by unfold Valida;infer_instance
def cabezas (i : ℕ) := (pendientes.filter (fun r=>decide (r%9=i))).map (·%65536)

def bits : List ℕ → ℕ
  | [] => 0
  | g :: L => (2^g) ||| bits L

theorem marca (L : List ℕ) : (bits L).testBit i=true ↔ i∈L := by
  induction L with
  | nil => simp [bits]
  | cons a L ih => rw [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons,eq_comm (a:=a)]

set_option maxHeartbeats 270000000 in
set_option maxRecDepth 72000 in
theorem tabla : (cabezas 0).length=1360 ∧ bits (cabezas 1)=bits (cabezas 0) ∧
    bits (cabezas 3)=bits (cabezas 0) ∧ bits (cabezas 6)=bits (cabezas 0) ∧
    bits (cabezas 7)=bits (cabezas 0) := by decide +kernel

attribute [local irreducible] T iterar peso pendientes cabezas
theorem lista (p : Valida i) : bits (cabezas i)=bits (cabezas 0) := by
  rcases p with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact tabla.2.1
  · exact tabla.2.2.1
  · exact tabla.2.2.2.1
  exact tabla.2.2.2.2

theorem clase (p : En r x) : Valida (x%9) := CodexBOrdenDeEntradas.restos p

theorem pertenece : g∈cabezas i ↔ ∃ r, Padre r ∧ r%9=i ∧ r%65536=g := by
  rw [cabezas,List.mem_map]
  simp only [List.mem_filter,decide_eq_true_eq,Padre,and_assoc]

theorem cambia (p : En r x) (b : x ≡ y [MOD 65536]) (v : Valida (y%9)) :
    En (y%589824) y := by
  have i : x%65536∈cabezas (x%9) :=
    pertenece.mpr ⟨r,p.1,by have := p.2;omega,by have := p.2;omega⟩
  rw [←marca,lista (clase p),←lista v,marca] at i
  obtain ⟨s,q,u,f⟩ := pertenece.mp i
  have h := (CodexBTachaPadres.padres.2 _ q).2
  have a : s ≡ y [MOD 9*65536] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 65536)).mp
      ⟨u,Eq.trans f b⟩
  have t : s%589824=y%589824 := a
  rw [Nat.mod_eq_of_lt h] at t
  exact ⟨t ▸ q,rfl⟩

end CodexBCincoCopias
#print axioms CodexBCincoCopias.tabla
#print axioms CodexBCincoCopias.pertenece
#print axioms CodexBCincoCopias.cambia
