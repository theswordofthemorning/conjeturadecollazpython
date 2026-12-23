import CodexBCertificadoDeCorte

/- Codex B · Los dos siguientes bits posibles generan como máximo
   47/25 veces el potencial antes de repartir el peso a partes iguales. -/
namespace CodexBPotencialDeCorte
open Salidas (T)
open CodexBTablaDeCortes CodexBEnsayoDeCorte
instance (x : ℕ) : Decidable (permite x) := by unfold permite;infer_instance
attribute [local irreducible] T marca valor
variable {r x y m : ℕ}

def W (x : ℕ) := valor (x%2187)
def sale (x : ℕ) := if permite x then W (T x) else 0

theorem certificado (a : r<2187) : 1000≤valor r ∧ valor r≤7020 ∧
    25*(valor (impar r)+(if marca r then valor (par r) else 0))≤47*valor r := by
  have c := List.all_eq_true.mp CodexBCertificadoDeCorte.potencial r (List.mem_range.mpr a)
  rwa [localiza,decide_eq_true_eq] at c

theorem cota (x : ℕ) : 1000≤W x ∧ W x≤7020 :=
  ⟨(certificado (Nat.mod_lt _ (by decide))).1,(certificado (Nat.mod_lt _ (by decide))).2.1⟩

theorem mitad (h : 2*x=y) : x%2187=1094*y%2187 := by
  rw [←h,←mul_assoc,show 1094*2=1+2187 by rfl,add_mul,one_mul,Nat.add_mul_mod_self_left]

theorem divide (e : x%2=0) :
    sale x=(if marca (x%2187) then valor (par (x%2187)) else 0) := by
  have h : 2*T x=x := by rw [T,ite_eq_left e];omega
  have f : T x%2187=par (x%2187) := by
    rw [mitad h,par,Nat.mul_mod 1094 x]
  have u : permite x ↔ marca (x%2187)=true := by rw [permite,e];simp
  by_cases g : marca (x%2187)=true
  · rw [sale,ite_eq_left (u.mpr g),ite_eq_left g,W,f]
  rw [sale,ite_eq_right (mt u.mp g),ite_eq_right g]

theorem triplica (e : x%2=1) : sale x=valor (impar (x%2187)) := by
  have h : 2*T x=3*x+1 := by rw [T,ite_eq_right (by omega : x%2≠0)];omega
  have g : (3*x+1)%2187=(3*(x%2187)+1)%2187 := by
    have a : x ≡ x%2187 [MOD 2187] := by rw [Nat.ModEq,Nat.mod_mod]
    exact (a.mul_left 3).add_right 1
  have f : T x%2187 = impar (x%2187) := by
    rw [mitad h,impar,Nat.mul_mod 1094 (3*x+1),g,←Nat.mul_mod]
  rw [sale,ite_eq_left (show permite x from Or.inl e),W,f]

theorem reparte (h : 2187∣m) (a : m%2=1) (x : ℕ) :
    25*(sale x+sale (x+m))≤47*W x := by
  have e : (x+m)%2187=x%2187 := by
    obtain ⟨k,rfl⟩ := h
    exact Nat.add_mul_mod_self_left _ _ _
  have p := (certificado (Nat.mod_lt x (by decide : 0<2187))).2.2
  rcases Nat.mod_two_eq_zero_or_one x with f|f
  · rw [divide f,triplica (show (x+m)%2=1 by omega),e,add_comm]
    exact p
  rw [triplica f,divide (show (x+m)%2=0 by omega),e]
  exact p

end CodexBPotencialDeCorte
#print axioms CodexBPotencialDeCorte.cota
#print axioms CodexBPotencialDeCorte.reparte
