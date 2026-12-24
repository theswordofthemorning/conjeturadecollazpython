import CodexBUnPeriodoDeDosCopiasSolapadas

/- Codex B · R520. Se eligen dos potencias próximas fijas y otra pareja coprima de tamaño arbitrario. Sus cuatro productos sitúan los dos periodos en una misma ventana binaria. -/
namespace CodexBLasCuatroEscalasDelPuente
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBLaFilaDeLosDieciocho (pico Acierta)
open CodexBTodasLasClasesEnCadaLinea (linea color positiva)
open CodexBUnSoloColorQueSeProlongue (todos)
open CodexBTrazo (Trazo)
open CodexBCopiasEnProgresion (quita)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana Franja franjas cabe levanta)
open CodexBDosPotenciasCasiIguales (cerca)
open CodexBAUnaHoraTodosLosDestinos (prepara)
open CodexBUnSufijoBinarioEsUnSufijoTernario (borra escribe)
open CodexBLaMismaPreguntaEnDosBases (Binarios Ternarios guarda observa simetria)
open CodexBLaIgualdadPasaATodasLasEscalasMixtas (Escala producto par)
open CodexBDosPeriodosEnElMismoIntervalo (Periodo junta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem distancias (m : ℕ) (h : 0<m) :
    ∃ a c, 0<c ∧ m*c<a ∧ Escala a ∧ Escala (a+c) := by
  obtain ⟨u,v,_,_,z,e,f⟩ := cerca h
  have g : Escala (2^v) := CodexBLaIgualdadPasaATodasLasEscalasMixtas.dos v
  have t : Escala (3^u) := CodexBLaIgualdadPasaATodasLasEscalasMixtas.tres u
  rcases lt_or_gt_of_ne z with l|l
  · obtain ⟨c,w⟩ := Nat.exists_eq_add_of_le l.le
    refine ⟨3^u,c,by omega,?_,t,by rw [←w];exact g⟩
    rw [w,mul_add,add_mul,one_mul] at f
    omega
  obtain ⟨c,w⟩ := Nat.exists_eq_add_of_le l.le
  refine ⟨2^v,c,by omega,?_,g,by rw [←w];exact t⟩
  rw [w,mul_add,add_mul,one_mul] at e
  omega

theorem marco (p q : ℕ) :
    ∃ a c r U, 0<c ∧ 0<r ∧ Escala a ∧ Escala (a+c) ∧
      (a+c)*p≤r ∧ r+2*(c*q)+1≤U ∧ U+1≤a*(p+1) := by
  obtain ⟨a,c,v,t,e,f⟩ := distancias (p+2*q+3) (by omega)
  let r := (a+c)*p+1
  refine ⟨a,c,r,r+2*(c*q)+1,v,by unfold r;omega,e,f,by unfold r;omega,le_rfl,?_⟩
  unfold r
  have u : (p+2*q+3)*c=c*p+2*(c*q)+3*c := by ring
  rw [u] at t
  rw [add_mul,Nat.mul_succ a p]
  omega

theorem variable_grande (h : 0<U) (H : ℕ) :
    ∃ k≥H, ∃ w : ℕ, 3^w≤2^k ∧ 2^k*U≤3^w*(U+1) := by
  obtain ⟨k,g,w,_,v,u⟩ := CodexBCualquierCocienteEntero.dentro h h H 0
  rw [mul_comm U] at v
  rw [mul_comm (U+1)] at u
  exact ⟨k,g,w,(Nat.lt_of_mul_lt_mul_right v).le,u.le⟩

theorem longitud (t : d≤b) (g : r+2*s+1≤U) : b*r+b*s+d*s≤b*U := by
  have v := Nat.mul_le_mul_left b g
  rw [show b*(r+2*s+1)=b*r+2*(b*s)+b by ring] at v
  have f := Nat.mul_le_mul_right s t
  omega

end CodexBLasCuatroEscalasDelPuente
#print axioms CodexBLasCuatroEscalasDelPuente.distancias
#print axioms CodexBLasCuatroEscalasDelPuente.marco
#print axioms CodexBLasCuatroEscalasDelPuente.variable_grande
#print axioms CodexBLasCuatroEscalasDelPuente.longitud
