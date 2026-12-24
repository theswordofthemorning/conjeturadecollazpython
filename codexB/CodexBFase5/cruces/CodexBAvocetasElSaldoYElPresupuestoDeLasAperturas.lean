import CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra

/- Codex B · R1664 · Avocetas. El número de aperturas es igual al de cierres más el saldo. Alcanzan las fichas para pagar apertura, rango y saldo. -/
namespace CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (Admite gasto total avanza quietas abren activas cierran rango saldo paso aperturas activacion cierre pausas)

theorem anterior (h : Admite (d+1) x y) : Admite d x y :=
  fun i t=>h i (by omega)

theorem cargo (d x y : ℕ) : total (d+1) x y=total d x y+gasto d x y :=
  sum_range_succ _ d

theorem balance_bruto (h : Admite d x y) :
    (cierran d x y).card+peso d y=(abren d x y).card+peso d x := by
  induction d with
  | zero => simp [abren,cierran,peso]
  | succ d ih =>
    have e := ih (anterior h)
    have a := h d (by omega)
    have b := h (d+1) le_rfl
    rw [cierre,aperturas]
    rw [paso d x,paso d y] at b ⊢
    by_cases f : avanza d x <;> by_cases g : avanza d y <;>
      by_cases l : peso d x<peso d y <;> simp [f,g,l] at b ⊢ <;> omega

theorem balance (h : Admite d x y) :
    (cierran d x y).card+saldo d x y=(abren d x y).card := by
  unfold saldo
  have := h d le_rfl
  have e := balance_bruto h
  omega

theorem contiene (d x y : ℕ) : (cierran d x y).card≤rango d x y := by
  apply card_le_card
  intro i hi
  obtain ⟨t,u,_⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨t,u⟩

theorem coste_bruto (h : Admite d x y) :
    (abren d x y).card+rango d x y+peso d y≤total d x y+peso d x := by
  induction d with
  | zero => simp [abren,rango,activas,total,peso]
  | succ d ih =>
    have e := ih (anterior h)
    have a := h d (by omega)
    have b := h (d+1) le_rfl
    rw [aperturas,activacion,cargo]
    unfold gasto
    rw [paso d x,paso d y] at b ⊢
    by_cases f : avanza d x <;> by_cases g : avanza d y <;>
      by_cases l : peso d x<peso d y <;> simp [f,g,l] at b ⊢ <;>
      first | omega | (split <;> omega)

theorem coste_min (h : Admite d x y) :
    (abren d x y).card+rango d x y+saldo d x y≤total d x y := by
  unfold saldo
  have := h d le_rfl
  have e := coste_bruto h
  omega

theorem tope (h : Admite d x y) (t : total d x y≤K) :
    2*(abren d x y).card≤K ∧ rango d x y+saldo d x y≤K-(abren d x y).card := by
  have a := balance h
  have b := contiene d x y
  have c := coste_min h
  omega

end CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas
#print axioms CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas.anterior
#print axioms CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas.cargo
#print axioms CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas.balance_bruto
#print axioms CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas.balance
#print axioms CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas.contiene
#print axioms CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas.coste_bruto
#print axioms CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas.coste_min
#print axioms CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas.tope
