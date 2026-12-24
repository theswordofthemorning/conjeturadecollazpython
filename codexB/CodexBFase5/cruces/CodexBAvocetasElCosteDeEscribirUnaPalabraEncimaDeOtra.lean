import CodexBAvocetasLoQueDariaUnRegistroExternoDeDemora

/- Codex B · R1663 · Avocetas. Si los pesos nunca bajan de una guía, un exceso paga una ficha en un avance y dos en una pausa de la guía. -/
namespace CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)

def Admite (d x y : ℕ) := ∀i≤d,peso i x≤peso i y
def avanza (i x : ℕ) := peso i x<peso (i+1) x
instance (i x : ℕ) : Decidable (avanza i x) := by unfold avanza;infer_instance

def gasto (i x y : ℕ) :=
  if peso (i+1) x<peso (i+1) y then (if avanza i x then 1 else 2) else 0
def total (d x y : ℕ) := ∑i ∈ range d,gasto i x y
def saldo (d x y : ℕ) := peso d y-peso d x

def quietas (d x : ℕ) := (range d).filter fun i=>¬avanza i x
def abren (d x y : ℕ) := (range d).filter fun i=>¬avanza i x ∧ avanza i y
def activas (d x y : ℕ) :=
  (range d).filter fun i=>avanza i x ∧ peso i x<peso i y
def cierran (d x y : ℕ) :=
  (range d).filter fun i=>(avanza i x ∧ peso i x<peso i y) ∧ ¬avanza i y
def rango (d x y : ℕ) := (activas d x y).card

theorem paso (i x : ℕ) :
    peso (i+1) x=peso i x+if avanza i x then 1 else 0 := by
  have e := partes i x
  have g := Nat.mod_lt (iterar i x) (by decide : 0<2)
  unfold avanza
  split <;> omega

theorem cuenta (P : ℕ→Prop) [DecidablePred P] (d : ℕ) :
    ((range (d+1)).filter P).card=((range d).filter P).card+if P d then 1 else 0 := by
  rw [range_add_one,filter_insert]
  split <;> simp

theorem aperturas (d x y : ℕ) :
    (abren (d+1) x y).card=(abren d x y).card+
      if ¬avanza d x ∧ avanza d y then 1 else 0 :=
  cuenta _ _

theorem activacion (d x y : ℕ) :
    rango (d+1) x y=rango d x y+
      if avanza d x ∧ peso d x<peso d y then 1 else 0 :=
  cuenta _ _

theorem cierre (d x y : ℕ) :
    (cierran (d+1) x y).card=(cierran d x y).card+
      if (avanza d x ∧ peso d x<peso d y) ∧ ¬avanza d y then 1 else 0 :=
  cuenta _ _

theorem pausas (d x : ℕ) : (quietas d x).card+peso d x=d := by
  induction d with
  | zero => simp [quietas,peso]
  | succ d ih =>
    unfold quietas at ih ⊢
    rw [cuenta,paso]
    split_ifs <;> omega

end CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra
#print axioms CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra.paso
#print axioms CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra.cuenta
#print axioms CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra.aperturas
#print axioms CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra.activacion
#print axioms CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra.cierre
#print axioms CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra.pausas
