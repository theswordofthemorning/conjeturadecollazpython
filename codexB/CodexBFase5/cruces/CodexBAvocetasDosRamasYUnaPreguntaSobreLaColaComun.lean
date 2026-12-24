import CodexBAvocetasUnaSolaCuentaExternaParaElTramoDeCuarentaYCuatroBits

/- Codex B · R1684 · Avocetas. La entrada a la cola se describe por la fecha, el peso y el destino. Las fechas del primer cruce se pueden estudiar sólo con mínimos enteros. -/
namespace CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun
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

def Rama (d u x z : ℕ) := Firme d x ∧ peso d x=u ∧ iterar d x=z
def Orden (d u k v : ℕ) := 2^d*3^v≤2^k*3^u
def Faltan (d u k v i : ℕ) := v≤minimo (k+i) ∧ u+minimo (k+i)<v+minimo (d+i+1)
def Empareja (d k i x y : ℕ) := Primer (d+i+1) x ∧ Primer (k+i+1) y

theorem minimo_le : minimo i≤w ↔ 2^i≤3^w :=
  ⟨fun t=>(piso i).trans (Nat.pow_le_pow_right (by decide) t),Nat.clog_le_of_le_pow⟩

theorem bajo : w<minimo i ↔ 3^w<2^i := by
  rw [←not_le,←not_le,minimo_le]

theorem monotono (t : i≤j) : minimo i≤minimo j :=
  Nat.clog_mono_right 3 (Nat.pow_le_pow_right (by decide) t)

theorem limite_peso (h : Rama d u x z) (j : ℕ) : peso (d+j) x=u+peso j z := by
  rw [suma,h.2.1,h.2.2]

theorem firmeza (h : Rama d u x z) : minimo d≤u :=
  minimo_le.mpr (by rw [←h.2.1];exact h.1 d le_rfl)

theorem ultima (h : Rama d u x z) (i : ℕ) :
    Primer (d+i+1) x ↔
    (∀j≤ i,minimo (d+j)≤u+peso j z) ∧ u+peso (i+1) z<minimo (d+i+1) := by
  unfold Primer
  rw [←bajo,show peso (d+i+1) x=u+peso (i+1) z by rw [add_assoc,limite_peso h]]
  apply and_congr_left
  intro _
  constructor
  · intro a j l
    rw [←limite_peso h]
    exact limite a (by omega)
  intro a j l
  rcases le_total j d with b|b
  · exact h.1 j b
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [←minimo_le,limite_peso h]
  exact a q (by omega)

end CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun
#print axioms CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun.minimo_le
#print axioms CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun.bajo
#print axioms CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun.monotono
#print axioms CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun.limite_peso
#print axioms CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun.firmeza
#print axioms CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun.ultima
