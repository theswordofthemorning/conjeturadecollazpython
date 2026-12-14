/- Cuenta exacta de los pesos sin ajuste en cualquier período de índices. -/
import DescensoExtensiones

namespace Extensiones
open Salidas TresUnos PlazoRama

def pascal : Nat → Nat → Nat
  | 0, s => if s=0 then 1 else 0
  | m+1, 0 => pascal m 0
  | m+1, s+1 => pascal m (s+1)+pascal m s

def capa (m s x : Nat) := decide (peso m x=s)

theorem hijos (m x : Nat) :
    peso (m+1) x=peso m x+iterar m x%2 ∧
    peso (m+1) (2^m+x)=peso m x+(1-iterar m x%2) := by
  rw [Nat.add_comm (2^m) x,show x+2^m=x+2^m*1 by simp,
    InicioTernario.peso_suma,InicioTernario.peso_suma m 1,Transporte.peso_correr,trasladar]
  have ho : 3^(peso m x)%2=1 := by rw [Nat.pow_mod]; simp
  simp only [peso, Nat.zero_add, Nat.mul_one]
  refine ⟨trivial, ?_⟩
  rw [Nat.add_mod (iterar m x), ho]
  omega

theorem pareja (m s : Nat) (l : List Nat) :
    l.countP (capa (m+1) s) + l.countP (capa (m+1) s ∘ (fun i => 2^m+i)) =
    l.countP (capa m s) + (if s=0 then 0 else l.countP (capa m (s-1))) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons,Function.comp_apply]
    obtain ⟨hp,hq⟩ := hijos m x
    simp only [capa,decide_eq_true_eq] at ih ⊢
    by_cases hs : s=0 <;> simp only [hs, if_true, if_false] at ih ⊢
    all_goals repeat' first | omega | split

theorem contar_capa (m s : Nat) : (List.range (2^m)).countP (capa m s)=pascal m s := by
  induction m generalizing s with
  | zero => simp [List.range_succ,capa,peso,pascal,eq_comm]
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_two,List.range_add,List.countP_append,List.countP_map,pareja]
    cases s with
    | zero => simp [ih,pascal]
    | succ s => simp [ih,pascal]

def capaU (a m s i : Nat) := capa m s (U (a+i))

theorem por_periodo (a m s : Nat) :
    (List.range (2^m)).countP (capaU a m s)=pascal m s := by
  rw [←contar_capa]
  conv => rhs; rw [←(permutacion 0 a m).countP_eq,List.countP_map]
  apply List.countP_congr
  intro i _
  change decide (peso m (U (a+i))=s)=true ↔ decide (peso m (U (a+i)%2^m)=s)=true
  have ht := Transporte.peso_correr m (U (a+i)%2^m) (U (a+i)/2^m)
  rw [Nat.mod_add_div] at ht
  rw [ht]

#print axioms hijos
#print axioms contar_capa
#print axioms por_periodo
end Extensiones
