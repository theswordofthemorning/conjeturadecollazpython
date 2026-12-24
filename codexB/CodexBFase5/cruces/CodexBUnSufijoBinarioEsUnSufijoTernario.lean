import CodexBHastaElUltimoBitPrescrito

/- Codex B · R515. Al borrar d bits de sufijo, la trayectoria deja un sufijo de tantos tritos como impares. Si los bits no eran todos cero, lo que queda no es múltiplo de tres. -/
namespace CodexBUnSufijoBinarioEsUnSufijoTernario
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem tope (h : i<2^d*r) : iterar d i<3^peso d i*r := by
  induction d generalizing i r with
  | zero => simpa [iterar,peso] using h
  | succ d ih =>
    rw [pow_succ,mul_right_comm _ 2 r] at h
    have t : T i<2^d*(3^peso 1 i*r) := by
      rw [show peso 1 i = i%2 by simp [peso]]
      by_cases g : i%2=0
      · rw [T,ite_eq_left g,g,pow_zero,one_mul];omega
      rw [T,ite_eq_right g,show i%2=1 by omega,pow_one]
      rw [show 2^d*(3*r)=3*(2^d*r) by ring]
      omega
    have v := ih t
    rw [show d+1=1+d by omega,sumar,Cota.sumaPeso,pow_add,mul_assoc]
    rw [show iterar 1 i=T i by rw [iterar,iterar]]
    convert v using 1;ring

theorem unidad (l : 0 < i) (h : i<2^d) : iterar d i%3≠0 := by
  intro t
  have w := Nat.le_of_dvd l ((CodexBFaseTrece.tres i d).mp t)
  omega

theorem borra (l : 0 < i) (h : i<2^d) :
    iterar d i%3≠0 ∧ iterar d i<3^peso d i := by
  exact ⟨unidad l h,by simpa using tope (r:=1) (by simpa using h : i<2^d*1)⟩

theorem anade (u : y%3≠0) (w : ℕ) :
    ∃ i, i%3≠0 ∧ Trazo (6*w) w i y := by
  induction w generalizing y with
  | zero => exact ⟨y,u,by simp [Trazo,iterar,peso]⟩
  | succ w ih =>
    obtain ⟨n,v,t⟩ := prepara (q:=1) (r:=1) u (by decide : CodexBAUnaHoraTodosLosDestinos.espera 1 1≤6)
    obtain ⟨i,h,b⟩ := ih (by norm_num : (1+3^1*n)%3≠0)
    refine ⟨i,h,?_⟩
    rw [Nat.mul_succ]
    exact CodexBTrazo.junta b ⟨v,t⟩

theorem escribe (u : y%3≠0) (h : y<3^w) :
    ∃ i, 0 < i ∧ i<2^(6*w) ∧ Trazo (6*w) w i y := by
  obtain ⟨i,v,t⟩ := anade u w
  exact ⟨i,by omega,cabe t h,t⟩

end CodexBUnSufijoBinarioEsUnSufijoTernario
#print axioms CodexBUnSufijoBinarioEsUnSufijoTernario.tope
#print axioms CodexBUnSufijoBinarioEsUnSufijoTernario.unidad
#print axioms CodexBUnSufijoBinarioEsUnSufijoTernario.borra
#print axioms CodexBUnSufijoBinarioEsUnSufijoTernario.anade
#print axioms CodexBUnSufijoBinarioEsUnSufijoTernario.escribe
