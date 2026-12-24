import CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos

/- Codex B · R2014 · Avocetas. Cada tramo lleva dos extremos para la fase final y para la suma, además de una cota inferior de las fases interiores. Dos comparaciones enteras indican cuándo se puede unir y cómo queda la fase final. -/
namespace CodexBAvocetasLosDatosQueSeConservanAlUnirDosSumasDeFases
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja escala limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo resta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R S : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (llega unica)
open CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia (total)
open CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales (positiva_total)
open CodexBAvocetasCadaDescarteActualizaCuatroResultadosDelLaboratorio (Proteccion lleva)
open CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues (valor peso_minimo tope tope_estricto)
open CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja (posible maxima caso valor_suma suma_maxima)
open CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque (crece cuenta Test falla)
open CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas (fase_positiva directa reescala recorta)
open CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos (unidad lee mul_i mul_s pos nneg uno adicion multiplo suelo techo menor mayor)

structure Ficha where
  largo : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  s : ℕ
  t : ℕ

def Bien (x : Ficha) := lee x.a≤fase x.largo ∧ fase x.largo≤lee x.b ∧
  (∀i<x.largo,lee x.c≤fase i) ∧
  lee x.s≤total x.largo ∧ total x.largo≤lee x.t

def Cabe (x y : Ficha) :=
  unidad*unidad<3*x.a*y.c ∧
    (unidad*unidad<3*x.a*y.a ∨ 3*x.b*y.b≤unidad*unidad)

def factor_final (x y : Ficha) := if unidad*unidad<3*x.a*y.a then (1:ℕ) else 3

def une (x y : Ficha) : Ficha :=
  ⟨x.largo+y.largo,factor_final x y*mul_i x.a y.a,factor_final x y*mul_s x.b y.b,
   min x.c (mul_i x.a y.c),x.s+mul_i x.a y.s,x.t+mul_s x.b y.t⟩

variable {x y : Ficha}

theorem fase_unida (f : Bien x) (g : Bien y) (h : Cabe x y) :
    fase (x.largo+y.largo)=factor_final x y*(fase x.largo*fase y.largo) := by
  unfold factor_final
  split
  next t =>
    simp only [Nat.cast_one,one_mul]
    exact directa ((menor t).trans_le (mul_le_mul f.1 g.1 (nneg _) (fase_positiva _).le))
  next t =>
    simp only [Nat.cast_ofNat]
    exact reescala ((mul_le_mul f.2.1 g.2.1 (fase_positiva _).le (nneg _)).trans
      (mayor (h.2.resolve_left t)))

theorem interior (f : Bien x) (g : Bien y) (h : Cabe x y) (l : i<y.largo) :
    1/3<fase x.largo*fase i :=
  (menor h.1).trans_le (mul_le_mul f.1 (g.2.2.1 i l) (nneg _) (fase_positiva _).le)

end CodexBAvocetasLosDatosQueSeConservanAlUnirDosSumasDeFases
#print axioms CodexBAvocetasLosDatosQueSeConservanAlUnirDosSumasDeFases.fase_unida
#print axioms CodexBAvocetasLosDatosQueSeConservanAlUnirDosSumasDeFases.interior
