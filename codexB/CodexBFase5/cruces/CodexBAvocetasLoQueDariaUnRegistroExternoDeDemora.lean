import CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos

/- Codex B · R1662 · Avocetas. La demora hasta uno es una premisa externa explícita sobre el atajo. Se deduce el alcance para todos los plazos y para todos los orígenes. -/
namespace CodexBAvocetasLoQueDariaUnRegistroExternoDeDemora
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
open CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes (recorta)
open CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos (tercios reducido_final)

def Demora := ∀x,1<x → x≤28000000000000000000 → ∃d≤2456,iterar d x=1

theorem tramo_externo (a : Datos36) (h : Demora) : Tramo 27999999999999999182 := by
  apply intervalo (by decide : 2≤2456) (recorta (largos a) (by decide))
  intro x t
  by_cases p : 1<x
  · obtain ⟨d,u,r⟩ := h x p (by omega)
    exact (equivalen (largos a x p) (by decide : 2456≤301993)).mp ⟨d,u,r.trans_lt p⟩
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
  · exact ⟨1,by decide,by decide +kernel⟩
  exact ⟨2,by decide,by decide +kernel⟩

theorem externo (a : Datos36) (h : Demora) : Cuadrado 10439860590 :=
  salto (tramo_externo a h) (by rw [reducido_final.1];decide)

theorem plazos (a : Datos36) (h : Demora) (p : 1<n)
    (l : d≤10439860590) (z : k≤10439860590) (q : ℕ) :
    Mismas d k n (n+2^d*3^k*q) :=
  traslada (externo a h) p l z q

end CodexBAvocetasLoQueDariaUnRegistroExternoDeDemora
#print axioms CodexBAvocetasLoQueDariaUnRegistroExternoDeDemora.tramo_externo
#print axioms CodexBAvocetasLoQueDariaUnRegistroExternoDeDemora.externo
#print axioms CodexBAvocetasLoQueDariaUnRegistroExternoDeDemora.plazos
