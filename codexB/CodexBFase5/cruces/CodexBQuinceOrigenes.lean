import CodexBLejosDelMenor
import CodexBDosHuecosDeTritos

/- Codex B · Retirar la parte común de un visitante de la V deja
   una órbita que empieza entre 1 y 15. Se contemplan todas sus fechas. -/
namespace CodexBQuinceOrigenes
open Salidas (T iterar sumar)
open Reinicios (peso)
open RelojPar (banda)
attribute [local irreducible] T iterar peso
variable {d n z h a b v y c i : ℕ}
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def caso (z n t : ℕ) := t≤80 ∧
  (79≤t → z=15 ∧ n=4) ∧
  (t=26 → (z=7 ∧ n=3) ∨ (z=9 ∧ n=5) ∨ (z=11 ∧ n=2) ∨ (z=14 ∧ n=4))
instance (z n t : ℕ) : Decidable (caso z n t) := by unfold caso;infer_instance

theorem tabla : ∀ z : Fin 16, ∀ n : Fin 13, caso z n (iterar n z) := by decide +kernel
theorem corta : ∀ z : Fin 16, iterar 12 z≤2 := by decide +kernel

theorem casos (e : z≤15) (n : ℕ) : caso z n (iterar n z) := by
  rcases lt_or_ge n 12 with f|f
  · exact tabla ⟨z,by omega⟩ ⟨n,by omega⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le f
  have l : iterar 12 z≤2 := corta ⟨z,by omega⟩
  have g : iterar (12+k) z≤2 := by
    induction k with
    | zero => exact l
    | succ k ih =>
      rw [←add_assoc,CodexBVisita.paso,T]
      split <;> omega
  unfold caso
  omega

theorem tablero (l : z≤15) (p : d=3 ∨ d=4)
    (a : banda h (3^d-1) (iterar n z)) :
    (d+h=4 ∧ z=15 ∧ n=4) ∨
    (d=3 ∧ h=0 ∧
      ((z=7 ∧ n=3) ∨ (z=9 ∧ n=5) ∨ (z=11 ∧ n=2) ∨ (z=14 ∧ n=4))) := by
  obtain ⟨t,f,g⟩ := casos l n
  unfold banda at a
  rw [Nat.sub_add_cancel (show 0<3^d by positivity),←pow_add] at a
  have u : h≤1 := by
    by_contra! q
    have r : 9≤3^h := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤h)
    have s : 2^h≤3^h := Nat.pow_le_pow_left (by decide) _
    rw [pow_add] at a
    rcases p with rfl|rfl <;> norm_num at a <;> omega
  rcases p with rfl|rfl <;> rcases (show h=0 ∨ h=1 by omega) with rfl|rfl <;>
    norm_num at a ⊢ <;> omega

theorem pequeno (e : 3^peso n z*c=3^(d+b+h)*v)
    (a : banda h (3^d-1) (iterar n z))
    (q : z+2^n*c<15+16*(3^b*v)) : z≤15 := by
  by_contra! g
  have m : 2^n*c<16*(3^b*v) := by omega
  have f : 2^n*3^(d+h)<16*3^peso n z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=3^b*v)
    calc
      _ = 2^n*(3^(d+b+h)*v) := by simp only [pow_add];ring
      _ = 3^peso n z*(2^n*c) := by rw [←e];ring
      _ < 3^peso n z*(16*(3^b*v)) := by gcongr
      _ = _ := by ring
  have t := a.2
  rw [Nat.sub_add_cancel (show 0<3^d by positivity),←pow_add,add_comm h] at t
  have l := (BasesPadres.cota n z).trans_lt (Nat.mul_lt_mul_of_pos_left t (by positivity))
  exact (l.trans f).not_ge (by rw [mul_comm 16];exact Nat.mul_le_mul_left _ g)

theorem reduce (p : d=3 ∨ d=4)
    (q : y<15+16*(3^b*v))
    (a : banda h (3^d-1+3^(d+b)*v) (iterar n y))
    (l : peso n y≤d+b+h) :
    ∃ z c, z≤15 ∧ y=z+2^n*c ∧ 3^peso n z*c=3^(d+b+h)*v ∧
      banda h (3^d-1) (iterar n z) := by
  obtain ⟨c,e⟩ := dvd_trans (pow_dvd_pow 3 l) (dvd_mul_right (3^(d+b+h)) v)
  obtain ⟨z,_,g,f,t⟩ := RelojPar.resta
    (by rcases p with rfl|rfl <;> decide : 0<3^d-1) a e.symm
  rw [g] at q
  rw [f] at e
  exact ⟨z,c,pequeno e.symm t q,g,e.symm,t⟩

end CodexBQuinceOrigenes
#print axioms CodexBQuinceOrigenes.casos
#print axioms CodexBQuinceOrigenes.tablero
#print axioms CodexBQuinceOrigenes.pequeno
#print axioms CodexBQuinceOrigenes.reduce
