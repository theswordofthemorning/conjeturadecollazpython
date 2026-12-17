/- Cantidad, plazo de la primera caída y altura inevitable de
   toda ruta a un menor. El único supuesto es el tamaño de X. -/
import FamiliaDoble
import TodoTecho
namespace TodoDoble
set_option exponentiation.threshold 10000
open Salidas MinimosTecho PalabrasExcursion BinomialesCaida PresupuestoDoble
variable {X M m h : Nat}

def ConPlazo (X m : Nat) := TodoTecho.Excursion X m ∧
  ∃ j, j^10000<X^2101 ∧ DosParesFinales.Primera m j

theorem cantidad (u : X<2^(h+1)) : X^8539<(2^(exponente h+1))^10000 := by
  refine Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left u (by decide : 8539≠0)) ?_
  rw [← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold exponente; omega)

theorem tiempo (g : 4194304≤h) (p : 2^h≤X) :
    (2^(plazo h+1))^10000≤X^2101 := by
  refine Nat.le_trans ?_ (Nat.pow_le_pow_left p 2101)
  rw [← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold plazo; omega)

theorem pasar (g : 4194304≤h) (p : 2^h≤X) (v : X^28<(M+1)^25)
    (y : FamiliaDoble.Baja M X h m) : ConPlazo X m := by
  obtain ⟨z,b,j,t,r⟩ := y
  refine ⟨⟨z.1,b,⟨j,r⟩,?_,?_⟩,?_⟩
  · intro l a
    obtain ⟨i,d,e⟩ := excursion z a
    exact ⟨i,d,Nat.lt_of_lt_of_le v (Nat.pow_le_pow_left (Nat.succ_le_of_lt e) _)⟩
  · intro L x s a
    have e : M<L := Nat.lt_of_not_ge (fun q => Nat.not_le.mpr a (z.2.2 _ (TodoTecho.ampliar s q)))
    exact Nat.lt_of_lt_of_le v (Nat.pow_le_pow_left (Nat.succ_le_of_lt e) _)
  obtain ⟨i,a,c⟩ := OctavaDoble.primero (P:=fun l => iterar l m<m) r
  have e : i≤j := Nat.le_of_not_lt (fun f => c j f r)
  have u := Nat.pow_lt_pow_left (Nat.lt_of_le_of_lt e t) (by decide : 10000≠0)
  exact ⟨i,Nat.lt_of_lt_of_le u (tiempo g p),a,fun k w => Nat.le_of_not_lt (c k w)⟩

set_option exponentiation.threshold 4194304 in
theorem todo (g : 2^4194304≤X) :
    ∃ B, X^8539<B^10000 ∧ Muchos B (ConPlazo X) := by
  have s : X≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) g)
  have a : 4194304≤X.log2 := (Nat.le_log2 s).mpr g
  have p := Nat.log2_self_le s
  have u := Nat.lt_log2_self (n:=X)
  obtain ⟨M,t,v⟩ := OctavaDoble.techo X
  refine ⟨_,cantidad u,?_⟩
  exact imagen (f:=id) (FamiliaDoble.octava a p u t v)
    (fun _ r => pasar a p v r) (fun _ _ _ _ e => e)

end TodoDoble
#print axioms TodoDoble.cantidad
#print axioms TodoDoble.tiempo
#print axioms TodoDoble.pasar
#print axioms TodoDoble.todo
