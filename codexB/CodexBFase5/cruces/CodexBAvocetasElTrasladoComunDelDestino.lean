import CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas

/- Codex B · R1523 · Avocetas. Al trasladar el origen por seis a la H, el cambio de destino es un múltiplo del factor ternario de todos los caminos de hasta H pasos. -/
namespace CodexBAvocetasElTrasladoComunDelDestino
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte completo)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis pequeno cruce orden)

def salto (H d n : ℕ) := 3^peso d n*(2^(H-d)*3^H)
def veces (H d n w : ℕ) := 3^peso d n*(2^(H-d)*3^(H-w))
def cambio (H d n k w : ℕ) := 2^k*veces H d n w

theorem factor (u : w≤H) :
    3^w*veces H d n w=salto H d n := by
  rw [veces,salto]
  calc
    _ = 3^peso d n*(2^(H-d)*(3^w*3^(H-w))) := by ring
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le u]

theorem traslado (u : d≤H) (n : ℕ) :
    iterar d (n+paso H)=iterar d n+salto H d n ∧ peso d (n+paso H)=peso d n := by
  have l : paso H=2^d*(2^(H-d)*3^H) := by
    rw [paso,←mul_assoc,←pow_add,Nat.add_sub_of_le u]
  rw [l]
  exact alzar ..

theorem producto (l : d≤H) (t : w≤H) :
    (2^d*3^w)*cambio H d n k w=(2^k*3^peso d n)*paso H := by
  calc
    _ = 2^k*2^d*(3^w*veces H d n w) := by rw [cambio];ring
    _ = (2^k*3^peso d n)*(2^d*2^(H-d)*3^H) := by rw [factor t,salto];ring
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le l,paso]

theorem socio (a : k≤H) (e : iterar k x=iterar d n) (l : d≤H) :
    iterar k (x+cambio H d n k (peso k x))=iterar d (n+paso H) := by
  rw [cambio,(alzar ..).1,factor ((pocos ..).trans a),e,(traslado l n).1]

end CodexBAvocetasElTrasladoComunDelDestino
#print axioms CodexBAvocetasElTrasladoComunDelDestino.factor
#print axioms CodexBAvocetasElTrasladoComunDelDestino.traslado
#print axioms CodexBAvocetasElTrasladoComunDelDestino.producto
#print axioms CodexBAvocetasElTrasladoComunDelDestino.socio
