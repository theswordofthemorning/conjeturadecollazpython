import InyeccionDirecta
import Level.Count.Comparison.CompactResult
import Censo
import Cota

/-!
  Todos los restos del módulo de Ratón. Se escoge la tabla de
  Banthia según el peso inicial. El censo de los 6800 usa seis costes.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime Salidas Reinicios
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {K : ℕ}
set_option exponentiation.threshold 2048
open Longitud
open Power Pace Rival Slide Descent Raices Five
local notation "clk" => CollatzLocal.Power.clock
variable {α β : ℝ}
open IgualdadIdentitaria QuinceMenos

def gasto : ℕ → ℕ
  | 11 => 203
  | 12 => 201
  | 13 => 200
  | 14 => 897
  | 15 => 895
  | 16 => 894
  | _ => 220

def duracion (w : ℕ) := if w≤13 then 257 else 951

theorem corto (hw : s≤13) :
    2^(241+1) ≤ 2^(gasto s)*3^(12+(2+s)) := by
  interval_cases s <;> decide +kernel

theorem largo (hw : 13<s) (hb : s≤16) :
    2^(935+1) ≤ 2^(gasto s)*3^(9+(2+s)) := by
  interval_cases s <;> decide +kernel

theorem modulos (hr : r<MF) :
    Cabe MF r (duracion (peso 16 r)) (gasto (peso 16 r)) := by
  unfold duracion
  split
  next h =>
    exact acopla (j:=16) (a:=2) (P:=15) full241
      ⟨by decide,by omega,by decide,hr.trans_le (by decide +kernel),corto h⟩
  next h =>
    have ht := Cota.tope 16 r
    exact acopla (j:=16) (a:=2) (P:=18) full935
      ⟨by decide,by omega,by decide,hr.trans_le (by decide +kernel),largo (by omega) ht⟩

theorem seis (h : r∈pendientes) :
    11≤peso 16 r ∧ peso 16 r≤16 ∧ r<MF := by
  have he := BasesPadres.finito
  have hh := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp he r h)).1
  refine ⟨?_,Cota.tope _ _,hh.2⟩
  let f := fun w : ℕ => if w<11 then 1 else 0
  have hz : ((pendientes.map inicial).map f).sum=0 :=
    suma_hist f _ perfil
  have hl : ∀ (s : List ℕ), (s.map f).sum=0 → ∀ y∈s, 11≤y := by
    intro s
    induction s with
    | nil => simp
    | cons x s ih =>
      rw [List.map_cons,List.sum_cons]
      intro he y hy
      rcases List.mem_cons.mp hy with rfl|hs
      · by_contra! h
        rw [show f y=1 from ite_eq_left h] at he
        omega
      exact ih (by omega) y hs
  exact hl _ hz _ (List.mem_map_of_mem h)

theorem padre (h : r∈pendientes) (hl : 9≤k)
    (hL : ∀ X≥512, X≤2^k*#(clockBand X)) (N : ℕ) :
    N / 2^(gasto (peso 16 r)+k) ≤ cantidadAP Banda.Cumple N MF r :=
  todoN (modulos (seis h).2.2) hl hL N

#print axioms corto
#print axioms largo
#print axioms modulos
#print axioms seis
#print axioms padre
end
end Destino
