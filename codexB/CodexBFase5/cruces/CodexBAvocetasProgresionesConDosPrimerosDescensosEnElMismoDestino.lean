import CodexBAvocetasDeCruzarLaPendienteABajarRealmente

/- Codex B · R1690 · Avocetas. Toda fecha permitida da una progresión con los dos cruces y una cola explícita donde son además primeros descensos en el mismo valor. -/
namespace CodexBAvocetasProgresionesConDosPrimerosDescensosEnElMismoDestino
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasEmpezarDespuesDelMinimo (Firme)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (Primer Corte mirar correcto verifica primero)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa estricto)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (Rama Orden Faltan Empareja minimo_le bajo monotono limite_peso firmeza ultima)
open CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto (despeja domina previa_sola condicion)
open CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida (perfil hay_cola tipo)
open CodexBAvocetasMoverElDestinoSinRomperLaReunion (subir salida ramas libre una_vez)
open CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible (Paralelas fabrica posible_iff misma_visita)
open CodexBAvocetasDeCruzarLaPendienteABajarRealmente (Descenso por_tamano por_acuerdo grande)

def Bajan (d k i x y : ℕ) :=
  Descenso (d+i+1) x ∧ Descenso (k+i+1) y ∧ iterar (d+i+1) x=iterar (k+i+1) y

theorem finales (a : Rama d u x z) (b : Rama k v y z) (o : Orden d u k v)
    (l : u≤L) (r : v≤L) (g : Faltan d u k v i) :
    ∃t<2^(i+1),∀m,Paralelas d u k v L x y i (t+2^(i+1)*m) ∧
      (max d k+i+1≤m → Bajan d k i
        (subir d u L x (t+2^(i+1)*m)) (subir k v L y (t+2^(i+1)*m))) := by
  obtain ⟨t,s,f⟩ := fabrica a b o l r g
  refine ⟨t,s,fun m=>⟨f m,fun w=>?_⟩⟩
  refine ⟨por_tamano (f m).1 ?_,por_tamano (f m).2 ?_,
    CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible.mismo_corte a b l r i _⟩
  · rw [add_assoc d i 1]
    exact grande (by omega) _ _ _ _
  rw [add_assoc k i 1]
  exact grande (by omega) _ _ _ _

theorem cortos (c : CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero.Cuadrado H)
    (a : Rama d u x z) (b : Rama k v y z) (s : 1<x) (r : 1<y)
    (g : Empareja d k i x y) (w : max d k+i+1≤H) : Bajan d k i x y := by
  refine ⟨por_acuerdo g.1 s c (by omega),por_acuerdo g.2 r c (by omega),?_⟩
  rw [add_assoc,add_assoc]
  exact misma_visita a b (i+1)

end CodexBAvocetasProgresionesConDosPrimerosDescensosEnElMismoDestino
#print axioms CodexBAvocetasProgresionesConDosPrimerosDescensosEnElMismoDestino.finales
#print axioms CodexBAvocetasProgresionesConDosPrimerosDescensosEnElMismoDestino.cortos
