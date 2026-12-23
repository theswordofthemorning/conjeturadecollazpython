import CodexBPegaEnUnaUve

/- Codex B · Se quitan L cifras binarias y se ponen P cifras
   ternarias. La división entera devuelve el mismo cociente
   en los dos extremos, aun cambiando de padre y de escala. -/
namespace CodexBCocienteDeUnaRuta
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue corte punta plazo)
open CodexBResiduoDeLaUve (M escala)
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (total union)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {w x y d b n : ℕ}
set_option maxHeartbeats 1450000

noncomputable def indice (w : ℕ) := w/escala w

theorem entero (d x : ℕ) : x/2^d = iterar d x/3^peso d x := by
  let r := x%2^d
  let t := x/2^d
  have e : r+2^d*t=x := Nat.mod_add_div _ _
  have h := alzar d r t
  rw [e] at h
  have a : iterar d r<3^peso d r := by
    have b : r<2^d*1 := by rw [mul_one];exact Nat.mod_lt _ (by positivity)
    simpa using CodexBResiduoTrazo.tamano b
  rw [h.1,h.2,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt a,zero_add]

theorem comun (d x n : ℕ) : x/(n*2^d) = iterar d x/(n*3^peso d x) := by
  rw [mul_comm n,mul_comm n,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,entero d x]

theorem normal (w : ℕ) : indice w=punta w/M := by
  let t := 3^(45-peso (corte w) w)*589824
  have l := (Cota.tope _ w).trans (plazo w)
  have a : escala w=t*2^corte w := mul_comm _ _
  have g : M=t*3^peso (corte w) w := by
    unfold M t
    rw [mul_right_comm,←pow_add,Nat.sub_add_cancel l]
  rw [indice,a,g]
  exact comun _ _ _

theorem igual (p : viajero w) (d : ℕ) :
    indice w/2^reloj w d = indice (sigue^[d] w)/3^total w d := by
  rw [normal,normal,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←union p d]
  exact comun _ _ _

theorem vertices (p : viajero w) (d : ℕ) :
    w/(escala w*2^reloj w d)=sigue^[d] w/(escala (sigue^[d] w)*3^total w d) := by
  rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
  exact igual p d

end CodexBCocienteDeUnaRuta
#print axioms CodexBCocienteDeUnaRuta.entero
#print axioms CodexBCocienteDeUnaRuta.comun
#print axioms CodexBCocienteDeUnaRuta.normal
#print axioms CodexBCocienteDeUnaRuta.igual
#print axioms CodexBCocienteDeUnaRuta.vertices
