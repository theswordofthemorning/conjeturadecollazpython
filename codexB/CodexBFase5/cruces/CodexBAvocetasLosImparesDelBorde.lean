import CodexBAvocetasElRestoAlSumarUno

/- Codex B · R1085 · Avocetas. En la última columna todas las ramas recorren d impares. Pasados otros t pasos con t al menos tres el resto es positivo y menor que tres a la t. -/
namespace CodexBAvocetasLosImparesDelBorde
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBAvocetasCopias (puntas Visita amplia)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasUnSaltoQueVuelveAlIntervalo (impares)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)
open CodexBAvocetasElRestoAlSumarUno (resto identidad limite nulo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def fila (m p : ℕ) := m*(p+1)-1

theorem mas (h : 0<m) (p : ℕ) : fila m p+1=m*(p+1) :=
  Nat.sub_add_cancel (by exact Nat.mul_pos h (Nat.succ_pos p))

theorem parte (h : a≤d) (p : ℕ) :
    iterar a (fila (2^d) p)+1=3^a*(2^(d-a)*(p+1)) := by
  have e : 2^d*(p+1)=2^a*(2^(d-a)*(p+1)) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h]
  unfold fila
  rw [e,impares (by positivity),Nat.sub_add_cancel (show 0<3^a*(2^(d-a)*(p+1)) by positivity)]

theorem final (d p : ℕ) : iterar d (fila (2^d) p)=fila (3^d) p :=
  impares (Nat.succ_pos p) d

theorem positivo (g : 3≤t) (h : p≤3) (d : ℕ) :
    0<resto t (fila (3^d) p) := by
  by_contra! e
  have s := nulo (Nat.eq_zero_of_le_zero e)
  rw [mas (by positivity)] at s
  have f := Nat.le_of_dvd (Nat.succ_pos p) ((dos_potencias d t).symm.dvd_of_dvd_mul_left s)
  have v := Nat.pow_le_pow_right (by decide : 0<2) g
  omega

theorem distancia (g : 2*(t+2)≤s) : 2^s*2^t*4<3^s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
  have v : 8^(t+2)<9^(t+2) :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  have u : 2^j≤3^j := Nat.pow_le_pow_left (by decide) _
  calc
    _ = 2^j * (2^2*2)^(t+2) := by rw [mul_pow,pow_add,pow_mul,pow_add 2 t]; ring
    _ < 3^j * (3^2)^(t+2) := Nat.mul_lt_mul_of_le_of_lt u v (by positivity)
    _ = _ := by rw [←pow_mul,←pow_add,add_comm]

end CodexBAvocetasLosImparesDelBorde
#print axioms CodexBAvocetasLosImparesDelBorde.mas
#print axioms CodexBAvocetasLosImparesDelBorde.parte
#print axioms CodexBAvocetasLosImparesDelBorde.final
#print axioms CodexBAvocetasLosImparesDelBorde.positivo
#print axioms CodexBAvocetasLosImparesDelBorde.distancia
