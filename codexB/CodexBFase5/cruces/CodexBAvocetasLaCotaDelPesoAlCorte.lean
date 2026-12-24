import CodexBAvocetasElUltimoCasoDelDeterminante

/- Codex B · R1064 · Avocetas. La cota externa para sumas y la cota interna de error obligan a un peso acotado independientemente de la altura. Se conserva la constante externa como parámetro. -/
namespace CodexBAvocetasLaCotaDelPesoAlCorte
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBEncuentroDieciseis (continua)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor)
open CodexBAvocetasCopias (puntas amplia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b d e i j k l m n p q r s t u v w x y z M : ℕ}
open CodexBAvocetasLasDosVisitasAlCorte (rama fin Salto Reparto Caso llega ordena)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasUmbral (crece)
open CodexBAvocetasElPesoDeUnaVisita (tramo inicial destino recorre total orden maximo)
open CodexBAvocetasRestosDeUnaRecta (resto cotas)
open CodexBAvocetasDosRestosUnError (palabra)
open CodexBAvocetasLasDosPendientes (Cerca)
open CodexBAvocetasElDeterminantePequeno (det cota)
open CodexBAvocetasElErrorAntesDelCorte (Franja entre salto determinante)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad)
open CodexBAvocetasElTerminoQueSobrevive (Unidad Visible Sumas Nivel termino)
open CodexBAvocetasCuandoSeSeparanLosRelojes (dte prod Cota cuatro)
open CodexBAvocetasUnSoloPasoEntreLlegadas (caso)
variable {C P D A B V L : ℤ}
open CodexBAvocetasDosRelojesVecinos (dos)
open CodexBAvocetasElUltimoCasoDelDeterminante (completo)

def coste (C : ℤ) : ℤ := 625^31*C*32^32

theorem combina (v : 0<C) (h : 0<P) (g : Cota C P D) (e : (2:ℤ)^w*|D|≤32*P) :
    (2:ℤ)^(w*32)≤coste C*P := by
  obtain ⟨M,u,l,b⟩ := g
  have s := pow_le_pow_left₀ h.le l 31
  rw [mul_pow] at s
  have r := s.trans (mul_le_mul_of_nonneg_left b (by positivity))
  have t := pow_le_pow_left₀ (by positivity) e 32
  rw [mul_pow,mul_pow] at t
  apply le_of_mul_le_mul_right _ (pow_pos h 31)
  rw [pow_mul]
  calc
    ((2:ℤ)^w)^32*P^31 ≤ (2^w)^32*(625^31*(C*|D|^32)) :=
      mul_le_mul_of_nonneg_left r (by positivity)
    _ = 625^31*C*((2^w)^32*|D|^32) := by ring
    _ ≤ 625^31*C*(32^32*P^32) := mul_le_mul_of_nonneg_left t (by positivity)
    _ = coste C*P*P^31 := by unfold coste;ring

theorem producto (x : a≤w) (y : b≤w) (u : n≤4*w+2) (v : m≤n) :
    prod n m a b≤(2:ℤ)^(8*w+6) := by
  have uno {j k : ℕ} (l : j≤w) (t : k≤4*w+2) :
      (3:ℤ)^j+2^k≤2^(4*w+3) := by
    have e : (3:ℤ)^j≤2^(4*w+2) := calc
      (3:ℤ)^j ≤ (2^2)^j := pow_le_pow_left₀ (by decide) (by decide) j
      _ = 2^(2*j) := (pow_mul ..).symm
      _ ≤ 2^(4*w+2) := pow_le_pow_right₀ (by decide) (by omega)
    have c := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) t
    rw [show 4*w+3=4*w+2+1 by omega,pow_succ]
    omega
  have h := mul_le_mul (uno x u) (uno y (v.trans u)) (by positivity) (by positivity)
  rw [←pow_add,show 4*w+3+(4*w+3)=8*w+6 by omega] at h
  exact h

theorem despeja (t : (2:ℤ)^(w*32)≤coste C*2^(8*w+6)) :
    (2:ℤ)^(24*w)≤coste C*64 := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ)<2^(8*w))
  rw [←pow_add,show 24*w+8*w=w*32 by omega]
  rw [pow_add,show (2:ℤ)^6=64 by decide] at t
  exact t.trans_eq (by ring)

theorem limitado (g : Caso d i p q r s n m) (h : 0 < i) (e : i<2^d)
    (f : Sumas C) : (2:ℤ)^(24*peso d i)≤coste C*64 := by
  have v := f.1
  apply despeja
  have k := g.reparto.1
  apply (combina v (by unfold prod;positivity) (completo g h e f) (by simpa only [prod,dte,mul_assoc] using determinante g)).trans
  exact mul_le_mul_of_nonneg_left (producto (Nat.sub_le ..) (Nat.sub_le ..)
    (maximo g.largo k h e).le g.orden) (by unfold coste;positivity)

end CodexBAvocetasLaCotaDelPesoAlCorte
#print axioms CodexBAvocetasLaCotaDelPesoAlCorte.combina
#print axioms CodexBAvocetasLaCotaDelPesoAlCorte.producto
#print axioms CodexBAvocetasLaCotaDelPesoAlCorte.despeja
#print axioms CodexBAvocetasLaCotaDelPesoAlCorte.limitado
