import CodexBAvocetasTodoElRelojEnLaLlegada

/- Codex B · R1110 · Avocetas. En cada salida se separa el coeficiente de la escala y la corrección. La corrección cruzada cabe en el espacio reservado. -/
namespace CodexBAvocetasLasDosCifrasDelReloj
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

def factor (t a m k p : ℕ) := 2^(t-a)*3^peso a (lista m k p)
def resto (t a m k p : ℕ) := 2^(t-a)*extra a (lista m k p)

theorem cabe (g : 3^t*(k+1)≤m) : k≤m := by
  have := Nat.le_mul_of_pos_left (k+1) (show 0<3^t by positivity)
  omega

theorem completa (g : k≤m) (p : ℕ) : lista m k p+k=m*(p+1) :=
  Nat.sub_add_cancel (g.trans (Nat.le_mul_of_pos_right m (Nat.succ_pos p)))

theorem salida (A : a≤t) (g : k≤m) (p : ℕ) :
    2^t*iterar a (lista m k p)+factor t a m k p*k=
    m*(factor t a m k p*(p+1))+resto t a m k p := by
  calc
    _ = 2^(t-a)*(2^a*iterar a (lista m k p))+factor t a m k p*k := by
      rw [←mul_assoc,←pow_add,Nat.sub_add_cancel A]
    _ = _ := by
      rw [(adicion ..).1]
      have e := congrArg (fun b=>2^(t-a)*3^peso a (lista m k p)*b) (completa g p)
      unfold factor resto
      nlinarith only [e]

theorem cotas (A : a≤t) (m k p : ℕ) :
    0<factor t a m k p ∧ factor t a m k p≤3^t ∧ resto t a m k p<3^t := by
  have z : 3^(t-a)*3^a=3^t := by rw [←pow_add,Nat.sub_add_cancel A]
  have b : 2^(t-a)≤3^(t-a) := Nat.pow_le_pow_left (by decide) _
  unfold factor resto
  exact ⟨by positivity,(Nat.mul_le_mul b (Nat.pow_le_pow_right (by decide) (pocos ..))).trans z.le,
    (Nat.mul_lt_mul_of_le_of_lt b (adicion ..).2 (by positivity)).trans_le z.le⟩

theorem cruza (A : a≤t) (B : b≤t) (g : 3^t*(k+1)≤m) (p q : ℕ) :
    resto t a m k p+factor t b m k q*k<m := by
  apply lt_of_lt_of_le _ g
  rw [mul_add,mul_one,add_comm (3^t*k)]
  exact Nat.add_lt_add_of_lt_of_le (cotas A ..).2.2 (Nat.mul_le_mul_right _ (cotas B ..).2.1)

end CodexBAvocetasLasDosCifrasDelReloj
#print axioms CodexBAvocetasLasDosCifrasDelReloj.cabe
#print axioms CodexBAvocetasLasDosCifrasDelReloj.completa
#print axioms CodexBAvocetasLasDosCifrasDelReloj.salida
#print axioms CodexBAvocetasLasDosCifrasDelReloj.cotas
#print axioms CodexBAvocetasLasDosCifrasDelReloj.cruza
