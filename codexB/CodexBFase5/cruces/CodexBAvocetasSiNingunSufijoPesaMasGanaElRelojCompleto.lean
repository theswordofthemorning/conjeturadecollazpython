import CodexBAvocetasUnaSolaUnidadEnLasDosParidades

/- Codex B · R1917 · Avocetas. Si un menor llega y no ha usado más impares en ningún sufijo propio, su pendiente es estrictamente mayor que la del origen. La comparación incluye el reloj cero. -/
namespace CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (SinAtajo ConAtajo alternativas)
open CodexBAvocetasTodaLaGuiaOUnSoloAtajo (libre toda_copia)
open CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord (congela)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla paridad avance ultimo tramo valor cero uno siguiente orden)

def Supera (n d k x : ℕ) := 2^k*3^peso d n<2^d*3^peso k x

theorem separar (t : i≤d) : peso d n=peso (d-i) n+tramo d i n := by
  have a := suma (d-i) i n
  rw [Nat.sub_add_cancel t] at a
  exact a

theorem obliga (l : k≤d) (o : valor d k n≤valor k k x) (p : x<n) :
    3^peso d n<2^(d-k)*3^peso k x := by
  have v : ultimo k k x=x := by rw [ultimo,Nat.sub_self,iterar]
  rw [valor,valor,v,show tramo k k x=peso k x by rw [tramo,v]] at o
  have a : dobla x<dobla n := by unfold dobla;omega
  apply Nat.lt_of_mul_lt_mul_right (a:=dobla n)
  calc
    _ = 3^tramo d k n*(3^peso (d-k) n*dobla n) := by rw [separar l,pow_add];ring
    _ ≤ 3^tramo d k n*(2^(d-k)*dobla (ultimo d k n)) :=
      Nat.mul_le_mul_left _ (avance ..)
    _ = 2^(d-k)*(3^tramo d k n*dobla (ultimo d k n)) := by ring
    _ ≤ 2^(d-k)*(3^peso k x*dobla x) := Nat.mul_le_mul_left _ o
    _ = 2^(d-k)*3^peso k x*dobla x := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left a (by positivity)

theorem a_tiempo (l : k≤d) (e : iterar k x=iterar d n) (p : x<n)
    (h : ∀i<k,tramo k i x≤tramo d i n) : Supera n d k x := by
  have t := obliga l (orden e le_rfl l h) p
  have u := Nat.mul_lt_mul_of_pos_left t (show 0<2^k by positivity)
  rwa [←mul_assoc,←pow_add,Nat.add_sub_of_le l] at u

end CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto
#print axioms CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto.separar
#print axioms CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto.obliga
#print axioms CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto.a_tiempo
