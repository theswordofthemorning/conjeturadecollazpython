import CodexBDosRestosYUnaRuta
import CodexBCuentaUnSoloSalto

/- Codex B · Si el ciclo es real, dos giros bastan para leer
   el entero en su resto de entrada. En contracción por al menos
   un factor dos basta un giro. No se presume el cierre. -/
namespace CodexBDosVueltasBastan
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue)
open CodexBResiduoDeLaUve (escala)
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (Trazo total)
open CodexBConstanteDeLaVuelta (necesaria)
open CodexBCocienteDeUnaRuta (indice igual)
open CodexBDosRestosYUnaRuta (menor entrada primero)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x d a b t : ℕ}
set_option maxHeartbeats 1250000

theorem aritmetica (l : 0<b) (r : b<a) (e : t/a=t/b) :
    (a-b)*(t/a)<b ∧ t<a*a ∧ (2*b≤a → t<a) := by
  have u : a*(t/a)≤t := Nat.mul_div_le _ _
  have v := Nat.mod_add_div t b
  rw [←e] at v
  have g := Nat.mod_lt t l
  have h : (a-b)*(t/a)<b := by rw [Nat.sub_mul];omega
  have m := Nat.le_mul_of_pos_left (t/a) (by omega : 0<a-b)
  refine ⟨h,?_,?_⟩
  · exact (Nat.div_lt_iff_lt_mul (l.trans r)).mp (by omega)
  intro c
  apply (Nat.div_eq_zero_iff_lt (l.trans r)).mp
  by_contra! z
  have := Nat.le_mul_of_pos_right (a-b) (Nat.pos_of_ne_zero z)
  omega

theorem escalon (p : viajero w) (l : 0<d) (e : sigue^[d] w=w) :
    let A := 2^reloj w d
    let C := 3^total w d
    (A-C)*(indice w/A)<C ∧ indice w<A*A ∧ (2*C≤A → indice w<A) := by
  have h := igual p d
  rw [e] at h
  exact aritmetica (by positivity) (necesaria p p l (fun _ _=>rfl) e).1 h

theorem lee (h : indice w<2^reloj w d) : menor w d=w := by
  have t := (Nat.div_lt_iff_lt_mul (CodexBCongruenciaDeTramos.positiva w)).mp h
  rw [menor,entrada,mul_comm]
  exact Nat.mod_eq_of_lt t

theorem doble (p : viajero w) (l : 0<d) (e : sigue^[d] w=w) : menor w (d+d)=w := by
  apply lee
  rw [CodexBVueltaDeUves.suma,e,pow_add]
  exact (escalon p l e).2.1

theorem fuerte (p : viajero w) (l : 0<d) (e : sigue^[d] w=w)
    (g : 2*3^total w d≤2^reloj w d) : menor w d=w :=
  lee ((escalon p l e).2.2 g)

theorem reconstruccion (p : viajero w) (l : 0<d) (e : sigue^[d] w=w)
    (q : viajero x) (h : Trazo w x (d+d)) : menor x (d+d)=w := by
  have a := (CodexBCongruenciaDeTramos.vertices p q).mp h
  have r := (CodexBDosRestosYUnaRuta.escalas p q h).1
  rw [menor,←r,←show w%entrada w (d+d)=x%entrada w (d+d) from a]
  exact doble p l e

end CodexBDosVueltasBastan
#print axioms CodexBDosVueltasBastan.aritmetica
#print axioms CodexBDosVueltasBastan.escalon
#print axioms CodexBDosVueltasBastan.doble
#print axioms CodexBDosVueltasBastan.fuerte
#print axioms CodexBDosVueltasBastan.reconstruccion
