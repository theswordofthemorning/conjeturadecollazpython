import CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo

/- Codex B · R1621 · Avocetas. La inversión exige pagar con el sumando del viajero inferior tanto la separación de los orígenes como la del par de pendientes. -/
namespace CodexBAvocetasElPrecioDeLaSeparacionEntreLosDosOrigenes
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo gana desde)
open CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde (minima esquina)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Cabe Mismas misma pasa)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo acuerdo alta)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja coeficiente primer_descenso equivalen)
open CodexBAvocetasDelCuadradoALosDosRelojesSinLimite (Total completo limita)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado Tramo finito amplia intervalo)
open CodexBAvocetasDosFraccionesConsecutivas (Par)
open CodexBAvocetasLosDosBordesEnUnaSolaLectura (cociente exacto exacto_sup)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra (valor inicial medio ultimo)

open CodexBAvocetasLosDosLadosDelSaltoEnTrescientosMilPasos (antes despues demora)
open CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen (prueba)
open CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos (Datos36 inicio siguiente final_del_censo todos largos)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil (cota)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (separa)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo valida_sup)
open CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva (traslada copias extremos)
open CodexBAvocetasElEncuentroQueInvierteLasDosPendientes (Vuelco orden firme siempre)
open CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo (evita exige_vuelco)

theorem paga (e : iterar k b=iterar d a)
    (t : (q+1)*(2^k*3^peso d a)≤q*(2^d*3^peso k b)) :
    (q+1)*b*3^peso d a≤q*(a*3^peso d a+extra d a) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^k)
  have p := (Nat.le_add_right _ (extra k b)).trans_eq (identidad k b).symm
  rw [e] at p
  calc
    _ = (q+1)*(2^k*3^peso d a)*b := by ring
    _ ≤ q*(2^d*3^peso k b)*b := Nat.mul_le_mul_right _ t
    _ = q*(2^d*(3^peso k b*b)) := by ring
    _ ≤ q*(2^d*(2^k*iterar d a)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p)
    _ = 2^k*(q*(2^d*iterar d a)) := by ring
    _ = _ := by rw [identidad,mul_comm _ a]

theorem resta (u : a≤b) (p : (q+1)*b*W≤q*(a*W+E)) :
    (b+q*(b-a))*W≤q*E := by
  rw [add_mul,one_mul,add_mul,mul_add,←mul_assoc q] at p
  rw [Nat.mul_sub,add_mul,Nat.sub_mul]
  have c := Nat.mul_le_mul_right W (Nat.mul_le_mul_left q u)
  omega

theorem precio (u : a≤b) (z : Previa d a) (e : iterar k b=iterar d a)
    (p : 0<q) (t : (q+1)*(2^k*3^peso d a)≤q*(2^d*3^peso k b)) :
    5000*(b+q*(b-a))<q*(759*d+7500) := by
  have h := Nat.mul_le_mul_left 5000 (resta u (paga e t))
  rw [←mul_assoc,mul_left_comm 5000 q] at h
  have g := h.trans_lt (Nat.mul_lt_mul_of_pos_left (cota z) p)
  rw [←mul_assoc q] at g
  exact Nat.lt_of_mul_lt_mul_right g

end CodexBAvocetasElPrecioDeLaSeparacionEntreLosDosOrigenes
#print axioms CodexBAvocetasElPrecioDeLaSeparacionEntreLosDosOrigenes.paga
#print axioms CodexBAvocetasElPrecioDeLaSeparacionEntreLosDosOrigenes.resta
#print axioms CodexBAvocetasElPrecioDeLaSeparacionEntreLosDosOrigenes.precio
