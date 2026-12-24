import CodexBAvocetasElTrasladoComunDelDestino

/- Codex B · R1524 · Avocetas. Ningún socio de la traslación alta queda por debajo de su propio desplazamiento inverso, por lo que el descenso de un bloque existe en los naturales. -/
namespace CodexBAvocetasElSocioSePuedeBajarUnBloque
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
open CodexBAvocetasElTrasladoComunDelDestino (salto veces cambio factor traslado producto socio)

theorem cabe (a : k≤H) (l : d≤H) (u : paso H≤n)
    (e : iterar k x=iterar d (n+paso H)) : cambio H d n k (peso k x)≤x := by
  have t := cruce e
  rw [(traslado l n).2,mul_add (2^k*3^peso d n),
    ←producto (k:=k) (n:=n) l ((pocos k x).trans a)] at t
  have q := pequeno a l x
  have v := Nat.le_mul_of_pos_left n (by positivity : 0<2^k*3^peso d n)
  exact Nat.le_of_mul_le_mul_left (by omega) (by positivity : 0<2^d*3^peso k x)

theorem baja (a : k≤H) (l : d≤H) (u : paso H≤n)
    (e : iterar k x=iterar d (n+paso H)) :
    ∃y,iterar k y=iterar d n ∧ x=y+cambio H d n k (peso k y) := by
  obtain ⟨y,r⟩ := Nat.exists_eq_add_of_le (cabe a l u e)
  rw [add_comm] at r
  have q : peso k x=peso k y := by
    exact (congrArg (peso k) r).trans (alzar ..).2
  rw [q] at r
  refine ⟨y,?_,r⟩
  rw [r,cambio,(alzar ..).1,factor ((pocos ..).trans a),(traslado l n).1] at e
  exact Nat.add_right_cancel e

end CodexBAvocetasElSocioSePuedeBajarUnBloque
#print axioms CodexBAvocetasElSocioSePuedeBajarUnBloque.cabe
#print axioms CodexBAvocetasElSocioSePuedeBajarUnBloque.baja
