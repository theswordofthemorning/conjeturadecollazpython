import CodexBAvocetasProgresionesConDosPrimerosDescensosEnElMismoDestino

/- Codex B · R1691 · Avocetas. La razón entre las pendientes debe ser menor que dos. Por debajo de dos la condición exacta se lee en una sola fase del peso mínimo. -/
namespace CodexBAvocetasElUmbralExactoDeLaFaseParaCruzarEnPareja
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
open CodexBAvocetasProgresionesConDosPrimerosDescensosEnElMismoDestino (Bajan finales)

theorem comparacion : u+minimo (k+i)<v+minimo (d+i+1) ↔
    3^u*3^minimo (k+i)<2^(d+i+1)*3^v := by
  rw [←pow_add]
  constructor
  · intro f
    by_contra! t
    have := despeja t
    omega
  intro f
  by_contra! t
  have a := Nat.pow_le_pow_right (by decide : 0<3) t
  rw [add_comm v (minimo _),pow_add] at a
  exact f.not_ge ((Nat.mul_le_mul_right _ (piso _)).trans a)

theorem razon : Faltan d u k v i ↔ v≤minimo (k+i) ∧
    (2^k*3^u)*3^minimo (k+i)<2*(2^d*3^v)*2^(k+i) := by
  unfold Faltan
  rw [comparacion]
  have e : 2*(2^d*3^v)*2^(k+i)=2^k*(2^(d+i+1)*3^v) := by
    rw [pow_add,pow_add,pow_add]
    ring
  rw [e,mul_assoc (2^k),Nat.mul_lt_mul_left (by positivity : 0<2^k)]

theorem tope (g : Faltan d u k v i) : 2^k*3^u<2*(2^d*3^v) := by
  have f := (razon.mp g).2
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ (piso _)).trans_lt f)

end CodexBAvocetasElUmbralExactoDeLaFaseParaCruzarEnPareja
#print axioms CodexBAvocetasElUmbralExactoDeLaFaseParaCruzarEnPareja.comparacion
#print axioms CodexBAvocetasElUmbralExactoDeLaFaseParaCruzarEnPareja.razon
#print axioms CodexBAvocetasElUmbralExactoDeLaFaseParaCruzarEnPareja.tope
