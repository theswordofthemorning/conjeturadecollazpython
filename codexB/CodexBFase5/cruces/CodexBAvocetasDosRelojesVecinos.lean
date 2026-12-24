import CodexBAvocetasCuandoSeSeparanLosRelojes

/- Codex B · R1062 · Avocetas. Si las diferencias de reloj son iguales o consecutivas, sus factores de dos son comparables con los de tres. Esto basta para aplicar al primer sumando la estimación de unidades. -/
namespace CodexBAvocetasDosRelojesVecinos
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

theorem uno (g : Franja w y p q n a) (h : y<3^w) (v : q>0) (l : p≤3) (t : 1≤w) :
    (2:ℤ)^n≤8*3^a := by
  unfold Franja at g
  dsimp only at g
  have e : (2:ℤ)≤2^w := by simpa using (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) t)
  have x : (y:ℤ)≤3^w := by exact_mod_cast h.le
  have rp : (p:ℤ)≤3 := by omega
  have rq : (1:ℤ)≤q := by omega
  have b := (mul_le_mul_of_nonneg_right e g.1).trans g.2
  have c : (y:ℤ)+3^w*p≤4*3^w := by
    linarith [mul_le_mul_of_nonneg_left rp (by positivity : (0:ℤ)≤3^w)]
  have u : (3:ℤ)^w≤y+3^w*q := by
    linarith [mul_le_mul_of_nonneg_left rq (by positivity : (0:ℤ)≤3^w),Int.natCast_nonneg y]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ)<3^w)
  linarith only [b,mul_le_mul_of_nonneg_left c (by positivity : (0:ℤ)≤3^a),
    mul_le_mul_of_nonneg_left u (by positivity : (0:ℤ)≤2^n)]

theorem compara (t : m≤n) (h : n≤m+1) (u : b≤a) (l : a≤b+1)
    (g : (2:ℤ)^n≤8*3^a ∨ (2:ℤ)^m≤8*3^b) :
    prod n m a b≤625*3^(a+b) := by
  have v := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) t
  have r := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) h
  have x := pow_le_pow_right₀ (by decide : (1:ℤ)≤3) u
  have y := pow_le_pow_right₀ (by decide : (1:ℤ)≤3) l
  rw [pow_succ] at r y
  unfold prod
  calc
    ((3:ℤ)^a+2^n)*(3^b+2^m) ≤ (25*3^a)*(25*3^b) := mul_le_mul (by omega) (by omega) (by positivity) (by positivity)
    _ = 625*3^(a+b) := by rw [pow_add];ring

theorem dos (g : Caso d i p q r s n m) (l : 2≤m) (h : 0 < i) (e : i<2^d)
    (f : Sumas C) :
    Cota C (prod n m (tramo d i n) (tramo d i m))
      (dte p q r s n m (tramo d i n) (tramo d i m)) := by
  apply cuatro g.reparto l g.orden f
  intro t
  obtain ⟨u,r'⟩ := orden g
  have a := g.orden
  have b := limite (show Firma d i (peso d i) (iterar d i) from ⟨e,rfl,rfl⟩)
  have v : 1≤peso d i := by
    have := positivo h d
    by_contra! o
    rw [show peso d i=0 by omega,pow_zero] at b
    omega
  have c := g.reparto
  unfold Reparto at c
  apply compara a t u (by omega)
  by_cases j : q>0
  · exact .inl (uno (salto g.largo) b j (by omega) v)
  exact .inr (uno (salto g.corto) b (by omega) (by omega) v)

end CodexBAvocetasDosRelojesVecinos
#print axioms CodexBAvocetasDosRelojesVecinos.uno
#print axioms CodexBAvocetasDosRelojesVecinos.compara
#print axioms CodexBAvocetasDosRelojesVecinos.dos
