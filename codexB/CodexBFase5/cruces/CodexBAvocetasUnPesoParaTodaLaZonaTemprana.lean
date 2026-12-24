import CodexBAvocetasLaCotaDelPesoAlCorte

/- Codex B · R1065 · Avocetas. Una sola estimación de sumas para los primos dos y tres limita el peso de todas las columnas que aciertan antes del corte o justo en él, en todas las alturas. -/
namespace CodexBAvocetasUnPesoParaTodaLaZonaTemprana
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
open CodexBAvocetasLaCotaDelPesoAlCorte (coste limitado)
variable {W H K : ℕ}

def Temprana (d i : ℕ) := acierta d (numero 0 1 d i)=true
def Acotados (W : ℕ) :=
  ∀ d i, 0 < i → i<2^d → Temprana d i → peso d i≤W
def umbral (C : ℤ) := Nat.log 2 (coste C*64).toNat / 24

theorem adelanta (g : acierta t (numero 0 1 d i)=true) (l : t≤d) : Temprana d i := by
  obtain ⟨k,h,a,b⟩ := (lectura ..).mp g
  exact (lectura ..).mpr ⟨k,h,amplia a l,amplia b l⟩

theorem finito (f : Sumas C) : Acotados (umbral C) := by
  intro d i h e g
  obtain ⟨p,q,r,s,n,m,u⟩ := ordena g
  have l := limitado u h e f
  have z : (2:ℕ)^(24*peso d i)≤(coste C*64).toNat := by
    apply (Int.le_toNat (by have := f.1;unfold coste;positivity)).mpr
    exact_mod_cast l
  have b := Nat.le_log_of_pow_le (by decide : 1<2) z
  unfold umbral
  omega

theorem todos (f : ∃ C, Sumas C) :
    ∃ W, ∀ d i t, 0 < i → i<2^d → t≤d → acierta t (numero 0 1 d i)=true → peso d i≤W := by
  obtain ⟨c,g⟩ := f
  exact ⟨umbral c,fun d i _ h e l v=>finito g d i h e (adelanta v l)⟩

end CodexBAvocetasUnPesoParaTodaLaZonaTemprana
#print axioms CodexBAvocetasUnPesoParaTodaLaZonaTemprana.adelanta
#print axioms CodexBAvocetasUnPesoParaTodaLaZonaTemprana.finito
#print axioms CodexBAvocetasUnPesoParaTodaLaZonaTemprana.todos
