import CodexBAvocetasTresCortesYCuatroBordesParaCuarentaYCuatroBits

/- Codex B · R1660 · Avocetas. Se precisa qué corte del mapa de cuarenta y cuatro bits basta como entrada y los alcances de cada una de las tres cotas. -/
namespace CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes
open CodexBAvocetasDosFraccionesConsecutivas (Par)
open CodexBAvocetasLosDosBordesEnUnaSolaLectura (cociente division exacto exacto_sup)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde)
open CodexBAvocetasElBordeReducidoDeLasDosPreguntas (reducido)
open CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen (cuota divisor tramo)
open CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos (borde_nuevo)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasUnIntervaloParaUnaRazonDePotenciasEnormes (Encierra paso sube doble)
open CodexBAvocetasLeerLosExponentesBitABit (caja encierra lee)
open CodexBAvocetasCuatroDatosPequenosDecidenElCoeficiente (escala prueba lectura pareja)
open CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro (primero segundo antiguo sigue menos luego palomar fin)
open CodexBAvocetasTresCortesYCuatroBordesParaCuarentaYCuatroBits (inicial medio tamano nuevo)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja equivalen)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado Tramo intervalo amplia)
open CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos (Datos36 todos largos)
open CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva (traslada copias extremos)
open CodexBAvocetasElBordeReducidoDeLasDosPreguntas (salto)
open CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos (sube)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo)
open Salidas (iterar)

def Censo (B D : ℕ) := ∀x<2^B,Cruza D x

theorem recorta (a : Cuadrado H) (t : K≤H) : Cuadrado K :=
  fun n p _ l _ g=>a n p _ (l.trans t) _ (g.trans t)

theorem tramo44 (a : Datos36) (h : 2≤D) (v : D≤1484) (u : Censo 44 D) :
    Tramo (17592186044415-D/3) := by
  apply intervalo h (recorta (largos a) (by omega : D≤301993))
  exact fun x l=>u x (by omega)

theorem cortes (a : Datos36) (h : 2≤D) (v : D≤1484) (u : Censo 44 D) :
    Cuadrado 3404483 ∧ Cuadrado 7475800 ∧ Cuadrado 7533846 := by
  have t := tramo44 a h v u
  refine ⟨amplia t ?_,salto t ?_,sube (largos a) (by decide : 46+1≤301993) t tamano.2 ?_⟩
  · rw [inicial.1]
    omega
  · rw [medio.1]
    omega
  rw [nuevo.1]
  omega

theorem plazos (a : Datos36) (h : 2≤D) (v : D≤1484) (u : Censo 44 D)
    (p : 1<n) (l : d≤7533846) (z : k≤7533846) (q : ℕ) :
    Mismas d k n (n+2^d*3^k*q) :=
  traslada (cortes a h v u).2.2 p l z q

end CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes
#print axioms CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes.recorta
#print axioms CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes.tramo44
#print axioms CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes.cortes
#print axioms CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes.plazos
