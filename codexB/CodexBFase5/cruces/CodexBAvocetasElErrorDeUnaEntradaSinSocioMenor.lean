import CodexBAvocetasLasCopiasAltasSonLasMenores

/- Codex B · R1339 · Avocetas. Una trayectoria que no baja hasta el corte tiene poco error afín si la fecha no supera el origen. -/
namespace CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva estreno)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa sube divide corta)
open CodexBAvocetasElPesoDeUnAntecesorInterior (tope)
open CodexBAvocetasLosCocientesDeLasCuatroRamas (partes)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen inicio)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico domina umbral extremos)
open CodexBAvocetasElMaximoEnLaAlturaDelResto (estreno_resto)
open CodexBAvocetasElResponsableTambienEsPregunta (Record)
open CodexBAvocetasUnMaximoSinEmpates (unidad no_iguales)
open CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos (piso)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasGanarPorLaPendiente (Domina gana producto nivel_bajo)
open CodexBAvocetasElMismoRecordEnTodasLasCopias (favorece obliga criterio principal baja_indice)
open CodexBAvocetasTodoPrefijoDeUnRecord (antes prefijo firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida abajo arriba modulo test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz arbol caracteriza)
open CodexBAvocetasLaVentajaDeUnPesoMenor (pierde)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence todas precede no_baja copia_menor)

theorem potencia (p : 0<n) (l : j≤n) (a : n≤ iterar j n)
    (b : extra j n≤peso j n*3^peso j n) : 2^j≤2*3^peso j n := by
  apply Nat.le_of_mul_le_mul_right _ p
  have h := (Nat.mul_le_mul_left (2^j) a).trans_eq (identidad j n)
  have t := b.trans (Nat.mul_le_mul_right _ ((pocos j n).trans l))
  rw [mul_comm n] at t
  rw [mul_assoc]
  omega

theorem corto (h : Vence d n) (l : d≤n) : extra d n≤peso d n*3^peso d n := by
  induction d with
  | zero => simp [extra]
  | succ d ih =>
    have b := ih (precede h (Nat.le_succ _)) (by omega)
    have c := potencia (by omega) (by omega) (no_baja h (Nat.le_succ _)) b
    rw [CodexBAvocetasLaFirmaDelSufijo.partes,extra]
    rcases Nat.mod_two_eq_zero_or_one (iterar d n) with e|e
    · rwa [e,ite_eq_left rfl,add_zero]
    rw [e,ite_eq_right (by decide : (1:ℕ)≠0),pow_succ]
    have g : 3*extra d n+2^d≤3*(peso d n*3^peso d n)+2*3^peso d n := by omega
    refine g.trans ?_
    have z : 0≤3^peso d n := Nat.zero_le _
    nlinarith

theorem acota (h : Vence d n) (l : d≤n) :
    2^d*iterar d n≤3^peso d n*(n+peso d n) := by
  rw [identidad,mul_add,mul_comm _ (peso d n)]
  exact Nat.add_le_add_left (corto h l) _

end CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor
#print axioms CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor.potencia
#print axioms CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor.corto
#print axioms CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor.acota
