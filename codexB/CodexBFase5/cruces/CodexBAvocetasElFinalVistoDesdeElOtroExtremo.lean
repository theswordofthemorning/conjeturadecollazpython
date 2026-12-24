import CodexBAvocetasLasDosEscalasDelReflejo

/- Codex B · R1105 · Avocetas. Al mirar una columna a distancia k del borde derecho, toda la trayectoria anterior al corte resta la distancia reflejada. A partir de ahí basta el término aditivo usual. -/
namespace CodexBAvocetasElFinalVistoDesdeElOtroExtremo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open CodexBAvocetasLasDosEscalasDelReflejo (escala pos tope sube techo cae suelo mitad)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasCopias (puntas)

def ramas (d k p : ℕ) := numero 0 1 d (2^d-k) p
def lista (m k p : ℕ) := m*(p+1)-k

theorem prefijo (g : k≤2^d) (b : a≤d) (p : ℕ) :
    iterar a (ramas d k p)+retro a k=escala a k*(2^(d-a)*(p+1)) := by
  have e : ramas d k p+k=2^a*(2^(d-a)*(p+1)) := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le b,mul_add,mul_one]
    simp only [ramas,numero,CodexBTodasLasClasesEnCadaLinea.linea,zero_add,one_mul]
    omega
  have v := simultanea e
  rw [comun e] at v
  exact v

theorem corte (g : k≤2^d) (p : ℕ) :
    iterar d (ramas d k p)+retro d k=escala d k*(p+1) := by
  simpa only [Nat.sub_self,pow_zero,one_mul] using prefijo g le_rfl p

theorem valor (g : k≤2^d) (p : ℕ) :
    iterar d (ramas d k p)=lista (escala d k) (retro d k) p := by
  unfold lista
  rw [←corte g,Nat.add_sub_cancel]

def extra (t x : ℕ) := 2^t*iterar t x-3^peso t x*x

theorem adicion (t x : ℕ) :
    2^t*iterar t x=3^peso t x*x+extra t x ∧ extra t x<3^t := by
  have h := (CodexBAvocetasRestosDeUnaRecta.cotas t x).2.2.1
  have b := CodexBAvocetasElIntervaloDeUnaPalabra.tope t x
  have e : (2:ℤ)^(t-peso t x)*3^peso t x≤3^t := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by decide : (0:ℤ)≤2) (by decide : (2:ℤ)≤3) _) (by positivity))
    rw [←pow_add,Nat.sub_add_cancel (pocos ..)]
  have t0 : 0<(2:ℤ)^t := by positivity
  unfold CodexBAvocetasRestosDeUnaRecta.resto at h b
  unfold CodexBAvocetasElIntervaloDeUnaPalabra.cima at b
  have u : 3^peso t x*x≤2^t*iterar t x := by exact_mod_cast (sub_nonneg.mp h)
  have v : 2^t*iterar t x<3^peso t x*x+3^t := by
    exact_mod_cast (show (2:ℤ)^t*iterar t x<3^peso t x*x+3^t by omega)
  unfold extra
  constructor <;> omega

end CodexBAvocetasElFinalVistoDesdeElOtroExtremo
#print axioms CodexBAvocetasElFinalVistoDesdeElOtroExtremo.prefijo
#print axioms CodexBAvocetasElFinalVistoDesdeElOtroExtremo.corte
#print axioms CodexBAvocetasElFinalVistoDesdeElOtroExtremo.valor
#print axioms CodexBAvocetasElFinalVistoDesdeElOtroExtremo.adicion
