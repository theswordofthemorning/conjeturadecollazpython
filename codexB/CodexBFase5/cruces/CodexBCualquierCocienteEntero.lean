import CodexBElPrimerCruceDeLaEscala

/- Codex B · R507. Con exponentes tan grandes como se quiera se puede fijar el cociente entero de dos a la k por x entre tres a la w. Sólo se usa aritmética natural. -/
namespace CodexBCualquierCocienteEntero
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBLaFilaDeLosDieciocho (pico Acierta Desde)
open CodexBHayTramosLimpiosDeCualquierLargo (Tramo)
open CodexBFilasEnteras (cada)
open CodexBHojaFija (claseDe)
open CodexBSincronia (Coinciden)
open CodexBTodasLasClasesEnCadaLinea (linea color bloque tramo cualquiera positiva)
open CodexBUnSoloColorQueSeProlongue (todos extiende incompatible despues)
open CodexBElPuenteEntreTresUves (vertice visible)
open CodexBTrazo (Trazo)
open CodexBTamanoSocio (limites)
open CodexBDosPotenciasCasiIguales (cerca)
open CodexBElPrimerCruceDeLaEscala (cruza)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


theorem dentro (p : 0<m) (l : 0<x) (K W : ℕ) :
    ∃ k≥K, ∃ w≥W, m*3^w<2^k*x ∧ 2^k*x<(m+1)*3^w := by
  obtain ⟨u,v,_,_,z,h,t⟩ := cerca p
  rcases lt_or_gt_of_ne z with g|g
  · let d := W+2^K*x
    have o : 2^K*x≤m*3^d := by
      have q := Nat.lt_pow_self (n:=d) (by decide : 1<3)
      exact le_trans (by unfold d at *;omega : 2^K*x≤3^d) (Nat.le_mul_of_pos_left _ p)
    obtain ⟨n,e,f⟩ := cruza (by positivity) g (by positivity) o
    refine ⟨K+v*n,by omega,d+u*n,by unfold d;omega,?_,?_⟩
    · rw [pow_add,pow_add,pow_mul,pow_mul]
      convert e using 1 <;> ring
    apply Nat.lt_of_mul_lt_mul_right (a:=3^u)
    rw [pow_add,pow_add,pow_mul,pow_mul]
    calc
      _ = (2^K*x)*(2^v)^n*3^u := by ring
      _ ≤ (m*3^d)*(3^u)^n*2^v := f
      _ = (m*2^v)*(3^d*(3^u)^n) := by ring
      _ < ((m+1)*3^u)*(3^d*(3^u)^n) := Nat.mul_lt_mul_of_pos_right t (by positivity)
      _ = _ := by ring
  let d := K+(m+1)*3^W
  have o : (m+1)*3^W≤2^d*x := by
    have q := Nat.lt_two_pow_self (n:=d)
    exact le_trans (by unfold d at *;omega : (m+1)*3^W≤2^d) (Nat.le_mul_of_pos_right _ l)
  obtain ⟨n,e,f⟩ := cruza (by positivity) g (by positivity) o
  refine ⟨d+v*n,by unfold d;omega,W+u*n,by omega,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=3^u)
    rw [pow_add,pow_add,pow_mul,pow_mul]
    calc
      _ = (m*3^u)*(3^W*(3^u)^n) := by ring
      _ < ((m+1)*2^v)*(3^W*(3^u)^n) := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = ((m+1)*3^W)*(3^u)^n*2^v := by ring
      _ ≤ (2^d*x)*(2^v)^n*3^u := f
      _ = _ := by ring
  rw [pow_add,pow_add,pow_mul,pow_mul]
  convert e using 1 <;> ring

theorem cociente (p : 0<m) (l : 0<x) (K W : ℕ) :
    ∃ k≥K, ∃ w≥W, (2^k*x)/3^w=m := by
  obtain ⟨k,v,w,h,u,t⟩ := dentro p l K W
  exact ⟨k,v,w,h,Nat.div_eq_of_lt_le u.le t⟩

end CodexBCualquierCocienteEntero
#print axioms CodexBCualquierCocienteEntero.dentro
#print axioms CodexBCualquierCocienteEntero.cociente
