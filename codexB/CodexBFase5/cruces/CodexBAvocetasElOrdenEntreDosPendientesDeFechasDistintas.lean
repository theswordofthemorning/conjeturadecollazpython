import CodexBAvocetasUnCorteExplicitoParaCualquierPrecision

/- Codex B · R1522 · Avocetas. Con ambas fechas a lo sumo H, una llegada a la misma altura desde un origen menor exige pendiente al menos tan grande cuando el origen mayor alcanza seis a la H. -/
namespace CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas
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

def paso (H : ℕ) := 2^H*3^H

theorem seis (H : ℕ) : paso H=6^H := by
  rw [paso,←mul_pow,show (2:ℕ)*3=6 by decide]

theorem pequeno (a : k≤H) (l : d≤H) (x : ℕ) :
    2^d*extra k x<paso H := by
  have t := diferencia k x
  have q : 0<2^k := by positivity
  have u : extra k x<3^H := lt_of_lt_of_le (by omega : extra k x<3^k)
    (Nat.pow_le_pow_right (by decide) a)
  exact (Nat.mul_lt_mul_of_pos_left u (by positivity : 0<2^d)).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l))

theorem cruce (e : iterar k x=iterar d n) :
    (2^d*3^peso k x)*x+2^d*extra k x=(2^k*3^peso d n)*n+2^k*extra d n := by
  rw [mul_assoc,mul_assoc (2^k),←mul_add,←mul_add,←identidad,←identidad,e]
  ring

theorem orden (a : k≤H) (l : d≤H) (u : paso H≤n)
    (t : x≤n) (e : iterar k x=iterar d n) :
    2^k*3^peso d n≤2^d*3^peso k x := by
  by_contra! q
  have z := Nat.mul_le_mul_right n (show 2^d*3^peso k x+1≤2^k*3^peso d n from q)
  rw [Nat.succ_mul] at z
  have f := Nat.mul_le_mul_left (2^d*3^peso k x) t
  have s := pequeno a l x
  have g := cruce e
  omega

end CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas
#print axioms CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas.seis
#print axioms CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas.pequeno
#print axioms CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas.cruce
#print axioms CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas.orden
