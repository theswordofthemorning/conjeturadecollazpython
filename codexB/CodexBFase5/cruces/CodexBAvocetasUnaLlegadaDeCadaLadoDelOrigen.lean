import CodexBAvocetasCompararDosRelojesEnCualquierOrden

/- Codex B · R1591 · Avocetas. Si dos viajeros se encuentran partiendo de lados opuestos de n y el de abajo tiene prefijos firmes, el de arriba no puede tener mayor pendiente más allá del borde. -/
namespace CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa origen)
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon baja)
open CodexBAvocetasElCosteDePerderSinUnSocioMenor (cancela)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde separa largo grado)

theorem comun (p : Previa d a) (u : a≤n) (v : n≤b) (e : iterar k b=iterar d a) :
    (2^d*3^peso k b)*(3*n)≤(2^k*3^peso d a)*(3*n+peso d a) := by
  have h := (Nat.mul_le_mul_left (3^peso k b) v).trans
    ((Nat.le_add_right (3^peso k b*b) (extra k b)).trans_eq (identidad k b).symm)
  rw [e] at h
  calc
    _ = 3*(2^d*(3^peso k b*n)) := by ring
    _ ≤ 3*(2^d*(2^k*iterar d a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = 2^k*(3*(2^d*iterar d a)) := by ring
    _ ≤ _ := by
      rw [mul_assoc (2^k) (3^peso d a)]
      exact Nat.mul_le_mul_left _ ((origen p).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ u) _)))

theorem orden (h : borde H<n) (t : d≤H) (l : k≤H) (p : Previa d a)
    (u : a≤n) (v : n≤b) (e : iterar k b=iterar d a) :
    2^d*3^peso k b≤2^k*3^peso d a := by
  by_contra! z
  have q := cancela (by positivity) (separa l t z) (comun p u v e)
  exact (largo h).not_ge (q.trans (Nat.mul_le_mul_left _ ((pocos ..).trans t)))

theorem firme (h : borde H<n) (t : d≤H) (p : Previa d a) (u : a≤n)
    (v : n≤ iterar d a) : 2^d≤3^peso d a := by
  have q := orden h t (Nat.zero_le H) p u v (by rw [iterar])
  simpa only [peso,pow_zero,mul_one,one_mul] using q

end CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen
#print axioms CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen.comun
#print axioms CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen.orden
#print axioms CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen.firme
