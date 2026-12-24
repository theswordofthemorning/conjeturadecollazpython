import CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo

/- Codex B · R1594 · Avocetas. Si una imagen subió en un múltiplo de la potencia de tres correspondiente al peso, el viajero se puede bajar en el múltiplo asociado de la potencia de dos sin salir de los naturales. -/
namespace CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen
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
open CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen (orden firme)
open CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina (socio propio)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (bloque)

theorem cabe (h : 3^peso k x*c≤ iterar k x) : 2^k*c≤x :=
  le_of_not_gt fun t=>h.not_gt (bloque t)

theorem deshace (e : iterar k x=y+3^peso k x*c) :
    ∃z,iterar k z=y ∧ x=z+2^k*c ∧ peso k x=peso k z := by
  obtain ⟨z,h⟩ := Nat.exists_eq_add_of_le (cabe ((Nat.le_add_left ..).trans_eq e.symm))
  rw [add_comm] at h
  have p : peso k x=peso k z := (congrArg (peso k) h).trans (alzar ..).2
  refine ⟨z,?_,h,p⟩
  rw [p,h,(alzar ..).1] at e
  exact Nat.add_right_cancel e

theorem cantidad (v : 3^k∣3^peso d n*t) (x : ℕ) :
    ∃c,3^peso d n*t=3^peso k x*c :=
  dvd_trans (pow_dvd_pow _ (pocos k x)) v

theorem empate (a : 3^w*t=3^u*c) (e : 2^k*3^w=2^d*3^u) :
    2^k*c=2^d*t := by
  apply Nat.eq_of_mul_eq_mul_left (show 0<3^u by positivity)
  rw [mul_left_comm,←a,←mul_assoc,e]
  ring

end CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen
#print axioms CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen.cabe
#print axioms CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen.deshace
#print axioms CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen.cantidad
#print axioms CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen.empate
