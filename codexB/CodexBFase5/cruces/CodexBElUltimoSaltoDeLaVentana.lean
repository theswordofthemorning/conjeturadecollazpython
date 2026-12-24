import CodexBTodosLosNuevesDelMapa
import CodexBCincoFechasDeAjuste

/- Codex B · R466. Una racha impar elegida en el tercio superior supera todos los puntos anteriores de todas las ramas observadas. -/
namespace CodexBElUltimoSaltoDeLaVentana
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta alinea)
open CodexBUnaUveMenosQueSemillas (Viajeros uves simetria)
open CodexBLaRelacionDePrimerEncuentro (Juntas previa)
open CodexBElPrecioDeUnCicloDesconocido (Periodico corte propiedades invierte)
open CodexBUnaCajaEnCualquierAltura (Caja Mucho alto bajo)
open CodexBLosPesosEnUnaSolaCoordenada (sitio sitio_menor llegan)
open CodexBLaCotaQueViajaConElIntervalo (junta_cotas traslada)
open CodexBElDeficitQueNuncaDisminuye (grupos total crece)
open CodexBContarAristasEnLugarDeParejas (bifurca enlaces finales es_bifurca)
open CodexBDeCadaAristaASuOrigen (pasos destino sale llega visita ultima frontera conserva)
open CodexBLaPrimeraUveAntesDeLaFecha (Admisibles Pronta certeza detecta exacta)
open CodexBLasUvesQueYaExistenEnLaVentana (para vistas abiertas hasta cabe seguros tiempo limite)
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ajeno solo_antes ninguno)
open CodexBSoloElCicloPuedeFingirUnaUve (candidatos salidas vueltas diagnostico residuo)
open CodexBCuantosDestinosEnCincoN (recta primera tempranas observadas)
open CodexBElMaximoEnUnaSolaProgresion (serie frente fila pertenece empieza aumenta largo copia)
open CodexBTodosLosNuevesDelMapa (tramo salto cardinal son bloque proporcion)
open CodexBCopiaSimultanea (D Q A alza cabecera)
open CodexBCincoFechasDeAjuste (prolonga)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


theorem atras (x n : ℕ) : x+1≤2^n*(iterar n x+1) := by
  induction n generalizing x with
  | zero => simp [iterar]
  | succ n ih =>
    have t : x+1≤2*(T x+1) := by unfold T;split <;> omega
    rw [iterar,pow_succ',mul_assoc]
    exact t.trans (Nat.mul_le_mul_left 2 (ih _))

theorem techo (x : ℕ) (l : i≤n) :
    2^n*(iterar i x+1)≤3^n*(x+1) := by
  induction n generalizing i x with
  | zero => simp [show i=0 by omega,iterar]
  | succ n ih =>
    rw [pow_succ' 2,pow_succ' 3,mul_assoc,mul_assoc]
    cases i with
    | zero =>
      have v := ih x (Nat.zero_le _)
      omega
    | succ i =>
      have t : 2*(T x+1)≤3*(x+1) := by unfold T;split <;> omega
      rw [iterar]
      calc
        _ ≤ 2*(3^n*(T x+1)) := Nat.mul_le_mul_left _ (ih _ (by omega))
        _ = 3^n*(2*(T x+1)) := by ring
        _ ≤ 3^n*(3*(x+1)) := Nat.mul_le_mul_left _ t
        _ = _ := by ring

theorem cima (p : peso n x=n) : 2^n*(iterar n x+1)=3^n*(x+1) := by
  induction n generalizing x with
  | zero => simp [iterar]
  | succ n ih =>
    rw [peso] at p
    have v := CodexBTrazo.cota n (T x)
    have t : 2*(T x+1)=3*(x+1) := by rw [T,ite_eq_right (by omega)];omega
    rw [iterar,pow_succ' 2,mul_assoc,ih (by omega : peso n (T x)=n),
      mul_left_comm 2,t,pow_succ 3,mul_assoc]

theorem reserva (l : 2*d≤n) : 2^n*2^d≤3^n := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  have e : (2^2*2)^d≤(3^2)^d := Nat.pow_le_pow_left (by decide) _
  rw [mul_pow,←pow_mul,←pow_mul] at e
  rw [pow_add,pow_add 3,mul_right_comm]
  exact Nat.mul_le_mul e (Nat.pow_le_pow_left (by decide) _)

theorem antes (p : 2*d≤n) (l : i<d+(n+1)) (y : ℕ) :
    2^n*(iterar i y+1)≤3^n*(iterar d y+1) := by
  rcases le_total i d with e|e
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le e
    have t := atras (iterar i y) q
    rw [←sumar] at t
    exact (Nat.mul_le_mul_left _ t).trans (by
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (reserva (by omega)))
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [sumar]
  exact techo _ (by omega)

theorem supera (p : 2*d≤n) (l : i<d+(n+1)) (h : peso (n+1) (iterar d x)=n+1)
    (t : 2*(iterar d y+1)<3*(iterar d x+1)) :
    iterar i y < iterar (d+(n+1)) x := by
  have v := antes p l y
  have u := cima h
  rw [pow_succ' 2,pow_succ' 3,mul_assoc,mul_assoc] at u
  have g := Nat.mul_lt_mul_of_pos_left t (by positivity : 0<3^n)
  rw [mul_left_comm _ 2,mul_left_comm _ 3,←u] at g
  rw [sumar d]
  have r := Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_le_mul_left 2 v).trans_lt g)
  have := Nat.lt_of_mul_lt_mul_left r
  omega

end CodexBElUltimoSaltoDeLaVentana
#print axioms CodexBElUltimoSaltoDeLaVentana.atras
#print axioms CodexBElUltimoSaltoDeLaVentana.techo
#print axioms CodexBElUltimoSaltoDeLaVentana.cima
#print axioms CodexBElUltimoSaltoDeLaVentana.reserva
#print axioms CodexBElUltimoSaltoDeLaVentana.antes
#print axioms CodexBElUltimoSaltoDeLaVentana.supera
