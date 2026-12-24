import CodexBElPuenteEntreTresUves

/- Codex B · R505. Dos potencias distintas de dos y tres a distancia proporcional arbitrariamente pequeña, por casillas enteras. -/
namespace CodexBDosPotenciasCasiIguales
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


def alto (i : ℕ) := Nat.log 2 (3^i)
def escala (i : ℕ) := 2^alto i
def casilla (m i : ℕ) := m*3^i/escala i

theorem limites_escala (i : ℕ) : escala i≤3^i ∧ 3^i<2*escala i := by
  have t := Nat.lt_pow_succ_log_self (by decide : 1<2) (3^i)
  rw [pow_succ,mul_comm] at t
  exact ⟨Nat.pow_log_le_self _ (by positivity),t⟩

theorem acota (p : 0<m) (i : ℕ) : casilla m i<2*m := by
  apply (Nat.div_lt_iff_lt_mul (by unfold escala;positivity : 0<escala i)).mpr
  have t := Nat.mul_lt_mul_of_pos_left (limites_escala i).2 p
  rwa [←mul_assoc,mul_comm m 2] at t

theorem borde (m i : ℕ) :
    m*3^i<(casilla m i+1)*escala i ∧ (casilla m i+1)*escala i≤(m+1)*3^i := by
  constructor
  · exact (Nat.div_lt_iff_lt_mul (by unfold escala;positivity : 0<escala i)).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul,add_mul,one_mul,mul_comm (casilla m i)]
  exact Nat.add_le_add (Nat.mul_div_le _ _) (limites_escala i).1

theorem pareja (p : 0<m) : ∃ i j, i<j ∧ j≤2*m ∧ casilla m i=casilla m j := by
  obtain ⟨i,t,j,u,a,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=range (2*m+1)) (t:=range (2*m)) (f:=casilla m) (by simp)
    (fun i _=>mem_range.mpr (acota p i))
  have f := mem_range.mp t
  have g := mem_range.mp u
  rcases lt_or_gt_of_ne a with l|l
  · exact ⟨i,j,l,by omega,e⟩
  exact ⟨j,i,l,by omega,e.symm⟩

theorem distintos (g : 0<u) (v : ℕ) : 3^u≠2^v := by
  rcases v with _|v
  · exact (Nat.one_lt_pow g.ne' (by decide : 1<3)).ne'
  intro t
  have w := congrArg (·%2) t
  rw [Nat.pow_mod,pow_succ 2, Nat.mul_mod_left] at w
  norm_num at w

theorem cerca (p : 0<m) : ∃ u v, 0<u ∧ u≤2*m ∧ 3^u≠2^v ∧
    m*3^u<(m+1)*2^v ∧ m*2^v<(m+1)*3^u := by
  obtain ⟨i,j,l,h,e⟩ := pareja p
  have f : alto i≤alto j := Nat.log_mono_right (Nat.pow_le_pow_right (by decide) l.le)
  obtain ⟨u,r⟩ := Nat.exists_eq_add_of_le l.le
  obtain ⟨v,s⟩ := Nat.exists_eq_add_of_le f
  have q : escala j=escala i*2^v := by unfold escala;rw [s,pow_add]
  have a : 3^j=3^i*3^u := by rw [r,pow_add]
  obtain ⟨c,d⟩ := borde m i
  obtain ⟨y,z⟩ := borde m j
  rw [←e,q,a,←mul_assoc,←mul_assoc] at y z
  refine ⟨u,v,by omega,by omega,distintos (by omega) v,?_,?_⟩
  · have w := y.trans_le (Nat.mul_le_mul_right (2^v) d)
    apply Nat.lt_of_mul_lt_mul_left (a:=3^i)
    convert w using 1 <;> ring
  have w := (Nat.mul_lt_mul_of_pos_right c (show 0<2^v by positivity)).trans_le z
  apply Nat.lt_of_mul_lt_mul_left (a:=3^i)
  convert w using 1 <;> ring

end CodexBDosPotenciasCasiIguales
#print axioms CodexBDosPotenciasCasiIguales.limites_escala
#print axioms CodexBDosPotenciasCasiIguales.acota
#print axioms CodexBDosPotenciasCasiIguales.borde
#print axioms CodexBDosPotenciasCasiIguales.pareja
#print axioms CodexBDosPotenciasCasiIguales.distintos
#print axioms CodexBDosPotenciasCasiIguales.cerca
