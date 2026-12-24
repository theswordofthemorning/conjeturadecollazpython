import CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro

/- Codex B · R1618 · Avocetas. Las dos últimas tablas reducen el coeficiente lineal del coste a 759/5000 con un término constante inferior a 3/2. -/
namespace CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLasDosDistanciasAlMayorInverso (arriba abajo posterior anterior)
open CodexBAvocetasUnaRuedaParaLasDosDistancias (pago tabla lugar cabe unica precio)
open CodexBAvocetasElCosteDeUnBloqueDePrefijos (acumula bloque)
open CodexBAvocetasReunirLosBloquesSinCobrarDosVecesElResto (Cobro inicio baja coste_total)
open CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro (largo84)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem largo485 : Cobro 1000000000 607822614 4198802828 :=
  baja largo84 (by decide : 0<485) (by decide +kernel) (by decide)

theorem largo1054 : Cobro 1000000000 607200000 4854415370 :=
  baja largo485 (by decide : 0<1054) (by decide +kernel) (by decide)


theorem cota (h : Previa d n) : 5000*extra d n<(759*d+7500)*3^peso d n := by
  have l := coste_total largo1054 (by decide) h
  apply Nat.lt_of_mul_lt_mul_left (a:=800000)
  rw [←mul_assoc,←mul_assoc]
  exact l.trans_le (Nat.mul_le_mul_right _ (by omega))

end CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil
#print axioms CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil.largo485
#print axioms CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil.largo1054
#print axioms CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil.cota
