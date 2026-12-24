import CodexBAvocetasElCambioDeUnPisoAlSiguiente

/- Codex B · R1317 · Avocetas. Una pérdida polinómica basta para contar récords a la misma altura que el binomial. -/
namespace CodexBAvocetasSinMargenDeAltura
open Salidas (T iterar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasLasFirmasNuevasQueResisten (Dificil testigo)
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas nuevas exacta)
open CodexBAvocetasLasListasQueSeCuentan (records pendientes cotas conserva)
open CodexBAvocetasLasDosContribucionesAUnPeso (pesados miembro)
open CodexBAvocetasCuantasPalabrasTienenCadaPeso (binomial)
open CodexBAvocetasElPrecioDeQuitarUnaFecha (proporcion)
open CodexBAvocetasElBinomialSeRecuperaConRecords (aproxima)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasMargenLogaritmicoParaLosRecords (gasto margen potencia vale coste)
open CodexBAvocetasElPrimerPesoQueCompensaLaAltura (umbral central ley suficiente piso techo posible positivo sube)
open CodexBAvocetasElCambioDeUnPisoAlSiguiente (igual uno crece tres varios)
open CodexBAvocetasUnaCotaExponencialParaLosRecords (crecen)

def factor (d : ℕ) := (4*(d+1)^4)^12*2*(d+1)^2

theorem alza (d : ℕ) : 3^(2*margen d)≤(4*(d+1)^4)^12 := by
  rw [margen,show 2*(3*gasto d)=6*gasto d by omega,pow_mul]
  have c : (3^6)^gasto d≤(2^12)^gasto d := Nat.pow_le_pow_left (by decide) _
  rw [←pow_mul 2,mul_comm 12,pow_mul 2] at c
  exact c.trans (Nat.pow_le_pow_left (potencia d).2 _)

theorem minimo (l : 4≤d) : 1≤(records d).card :=
  le_trans (by decide : 1≤2^1) ((crecen 1 (by decide)).trans (card_le_card (conserva l)))

theorem recorta (l : 4≤d) :
    central (d-2*margen d)≤2*(d+1)^2*(records d).card := by
  by_cases a : d≤2*margen d
  · rw [Nat.sub_eq_zero_of_le a,show central 0=1 by decide]
    exact (minimo l).trans (Nat.le_mul_of_pos_left _ (by positivity))
  let m := d-2*margen d
  have h : m≤d := Nat.sub_le _ _
  have b := piso m
  have p : 0<umbral m := by
    have v : 0<m := Nat.sub_pos_of_lt (lt_of_not_ge a)
    omega
  have c := coste h (suficiente m) p
  have e : m+2*margen d=d := Nat.sub_add_cancel (by omega)
  rw [e,←mul_assoc] at c
  refine c.trans (Nat.mul_le_mul_right _ ?_)
  rw [mul_assoc,pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) ((posible m).trans (by omega)))

theorem mismo_piso (l : 4≤d) : central d≤factor d*(records d).card := by
  have a : central d≤central (d-2*margen d+2*margen d) := by
    have v : Monotone central := monotone_nat_of_le_succ crece
    exact v (by omega)
  have b := (a.trans (varios ..)).trans (Nat.mul_le_mul (alza d) (recorta l))
  unfold factor
  simpa only [mul_assoc] using b

end CodexBAvocetasSinMargenDeAltura
#print axioms CodexBAvocetasSinMargenDeAltura.alza
#print axioms CodexBAvocetasSinMargenDeAltura.minimo
#print axioms CodexBAvocetasSinMargenDeAltura.recorta
#print axioms CodexBAvocetasSinMargenDeAltura.mismo_piso
