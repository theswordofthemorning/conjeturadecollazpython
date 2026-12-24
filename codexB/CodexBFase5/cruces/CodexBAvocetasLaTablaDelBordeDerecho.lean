import CodexBAvocetasLaSegundaCoordenadaDeLaTabla

/- Codex B · R1113 · Avocetas. Una tabla de tamaño fijo da la respuesta exacta a distancia k salvo en una cantidad explícitamente acotada de alturas. La misma tabla sirve para todo k. -/
namespace CodexBAvocetasLaTablaDelBordeDerecho
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open CodexBAvocetasLasDosEscalasDelReflejo (escala pos tope sube techo cae suelo mitad)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (ramas lista prefijo corte valor extra adicion)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
variable {A B D E F G J K Q R U V X : ℕ}
open CodexBAvocetasElPrecioDeUnRelojAnterior (separa grande gasto)
open CodexBAvocetasElPocoCrecimientoDeUnaVisita (coste umbral tiempo lento grande_umbral)
open CodexBAvocetasNingunRelojAntesDelCorte (Alta alta espacio previo)
open CodexBAvocetasTrasladarLasDosReuniones (cambia lee)
open CodexBAvocetasTodoElRelojEnLaLlegada (tableroK cita acierto margen)
open CodexBAvocetasLasDosCifrasDelReloj (factor resto cabe completa salida cotas cruza)
open CodexBAvocetasUnRepresentantePorResiduo (igual)
open CodexBAvocetasLaDistanciaQuePermiteUnaCita (separa necesaria corta)
open CodexBAvocetasLaSegundaCoordenadaDeLaTabla (reuniones)
open CodexBAvocetasLasAlturasDePocoCrecimiento (bajas cuenta_bajas)
open Finset

def muestra (t x r : ℕ) := 2^t*(3^t*(x+1))+r
def tabla (t x r : ℕ) :=
  decide (x<3^t) && acierta t (lista (muestra t x r) x)
def fila (t d k : ℕ) := tabla t (retro d k) (escala d k%2^t)

theorem grande (t x r : ℕ) : 3^t*(x+1)≤muestra t x r :=
  (Nat.le_mul_of_pos_left _ (show 0<2^t by positivity)).trans (Nat.le_add_right ..)

theorem residuo (t x m : ℕ) : m ≡ muestra t x (m%2^t) [MOD 2^t] := by
  have b : m ≡ m%2^t [MOD 2^t] := (Nat.mod_mod ..).symm
  exact b.trans Nat.ModEq.modulus_mul_add.symm

theorem finito (g : 3^t*(x+1)≤m) :
    acierta t (lista m x)=true ↔ tabla t x (m%2^t)=true := by
  have e := lee (f:=lista m x) (g:=lista (muestra t x (m%2^t)) x)
    (fun p _ q _=>reuniones g (grande ..) (residuo ..) p q)
  rw [tabla,Bool.and_eq_true,decide_eq_true_eq,←e]
  exact ⟨fun b=>⟨necesaria g b,b⟩,And.right⟩

theorem equivale (g : Alta d k t) (h : 0<k) (z : 3≤t) :
    tableroK d k t=true ↔ fila t d k=true :=
  (acierto g h z).trans (finito (margen g h))

theorem positivo (t : ℕ) (h : 0<k) : 0<umbral t k := by unfold umbral coste;positivity

theorem errores (h : 0<k) (z : 3≤t) (n : ℕ) :
    ((range n).filter fun d=>tableroK d k t≠fila t d k).card<umbral t k*(4*k-1) := by
  apply lt_of_le_of_lt _ (cuenta_bajas h (positivo t h) n)
  apply card_le_card
  intro d a
  obtain ⟨l,u⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨l,?_⟩
  by_contra! r
  have v := equivale (d:=d) (t:=t) r h z
  exact u (Bool.eq_iff_iff.mpr v)

theorem estable (h : 0<k) (z : 3≤t) :
    ∃ H, ∀d≥H, tableroK d k t=true ↔ fila t d k=true := by
  obtain ⟨H,b⟩ := CodexBAvocetasLasAlturasDePocoCrecimiento.mas h (positivo t h)
  exact ⟨H,fun _ l=>equivale (b _ l) h z⟩

end CodexBAvocetasLaTablaDelBordeDerecho
#print axioms CodexBAvocetasLaTablaDelBordeDerecho.grande
#print axioms CodexBAvocetasLaTablaDelBordeDerecho.residuo
#print axioms CodexBAvocetasLaTablaDelBordeDerecho.finito
#print axioms CodexBAvocetasLaTablaDelBordeDerecho.equivale
#print axioms CodexBAvocetasLaTablaDelBordeDerecho.positivo
#print axioms CodexBAvocetasLaTablaDelBordeDerecho.errores
#print axioms CodexBAvocetasLaTablaDelBordeDerecho.estable
