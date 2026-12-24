import CodexBAvocetasReunirLosBloquesSinCobrarDosVecesElResto

/- Codex B · R1617 · Avocetas. La primera cadena de bloques prueba una cota para todos los prefijos firmes con enteros de pequeña longitud. -/
namespace CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro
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

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem largo2 : Cobro 1000000000 833333334 166666666 :=
  baja (inicio 1000000000) (by decide : 0<2) (by decide +kernel) (by decide)

theorem largo3 : Cobro 1000000000 750000001 333333332 :=
  baja largo2 (by decide : 0<3) (by decide +kernel) (by decide)

theorem largo5 : Cobro 1000000000 718518519 459259260 :=
  baja largo3 (by decide : 0<5) (by decide +kernel) (by decide)

theorem largo8 : Cobro 1000000000 663065845 847427978 :=
  baja largo5 (by decide : 0<8) (by decide +kernel) (by decide)

theorem largo11 : Cobro 1000000000 656516337 912923058 :=
  baja largo8 (by decide : 0<11) (by decide +kernel) (by decide)

theorem largo19 : Cobro 1000000000 628467963 1417793790 :=
  baja largo11 (by decide : 0<19) (by decide +kernel) (by decide)

theorem largo46 : Cobro 1000000000 621548211 1729182630 :=
  baja largo19 (by decide : 0<46) (by decide +kernel) (by decide)

theorem largo65 : Cobro 1000000000 615384944 2123631718 :=
  baja largo46 (by decide : 0<65) (by decide +kernel) (by decide)

theorem largo84 : Cobro 1000000000 611432334 2451698348 :=
  baja largo65 (by decide : 0<84) (by decide +kernel) (by decide)

end CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro
#print axioms CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro.largo2
#print axioms CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro.largo3
#print axioms CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro.largo5
#print axioms CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro.largo8
#print axioms CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro.largo11
#print axioms CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro.largo19
#print axioms CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro.largo46
#print axioms CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro.largo65
#print axioms CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro.largo84
