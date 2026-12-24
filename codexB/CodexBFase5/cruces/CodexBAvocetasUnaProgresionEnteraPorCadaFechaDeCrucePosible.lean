import CodexBAvocetasMoverElDestinoSinRomperLaReunion

/- Codex B · R1688 · Avocetas. Toda fecha permitida por la regla de los dos mínimos se realiza en una progresión de parámetros de paso binario y sólo esas fechas se realizan. -/
namespace CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible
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

def Paralelas (d u k v L x y i t : ℕ) :=
  Empareja d k i (subir d u L x t) (subir k v L y t)

theorem fabrica (a : Rama d u x z) (b : Rama k v y z) (o : Orden d u k v)
    (l : u≤L) (r : v≤L) (g : Faltan d u k v i) :
    ∃t<2^(i+1),∀m,Paralelas d u k v L x y i (t+2^(i+1)*m) := by
  obtain ⟨w,_,e⟩ := hay_cola k v i
  obtain ⟨t,s,f⟩ := libre L z (i+1) w
  refine ⟨t,s,fun m=>?_⟩
  obtain ⟨a₁,b₁⟩ := ramas a b l r (t+2^(i+1)*m)
  exact (condicion a₁ b₁ o).mpr ⟨tipo b₁ g o fun j h=>
    (decide_pesos.mp (f m) j h).trans (e j h),g⟩

theorem posible_iff (a : Rama d u x z) (b : Rama k v y z) (o : Orden d u k v)
    (l : u≤L) (r : v≤L) :
    (∃t,Paralelas d u k v L x y i t) ↔ Faltan d u k v i := by
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨c,f⟩ := ramas a b l r t
    exact ((condicion c f o).mp e).2
  intro g
  obtain ⟨t,_,f⟩ := fabrica a b o l r g
  exact ⟨_,f 0⟩

theorem misma_visita (a : Rama d u x z) (b : Rama k v y z) (j : ℕ) :
    iterar (d+j) x=iterar (k+j) y := by
  rw [sumar,sumar,a.2.2,b.2.2]

theorem mismo_corte (a : Rama d u x z) (b : Rama k v y z) (l : u≤L) (r : v≤L)
    (i t : ℕ) :
    iterar (d+i+1) (subir d u L x t)=iterar (k+i+1) (subir k v L y t) := by
  obtain ⟨c,f⟩ := ramas a b l r t
  rw [add_assoc,add_assoc]
  exact misma_visita c f (i+1)

end CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible
#print axioms CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible.fabrica
#print axioms CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible.posible_iff
#print axioms CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible.misma_visita
#print axioms CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible.mismo_corte
