import CodexBAvocetasElSaltoQuePagaUnImpar

/- Codex B · R1067 · Avocetas. De la pareja sin rama cero se obtiene un límite universal para el adelanto. Entre la reunión y el corte quedan menos de tres pasos por impar de la columna. -/
namespace CodexBAvocetasElAdelantoDelSegundoPar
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
open CodexBAvocetasUnPesoParaTodaLaZonaTemprana (Temprana Acotados umbral adelanta finito)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnSoloPasoEntreLlegadas (coef)
open CodexBAvocetasElTerminoQueSobrevive (Sumas)
variable {W H K : ℕ}
open CodexBAvocetasElSaltoQuePagaUnImpar (paso cuatro interior salto)

def Visita (d i t p q n : ℕ) := 0<n ∧ n≤t ∧
  iterar t (rama d i p)=iterar (t-n) (rama d i q)

theorem extiende (g : Visita d i t p q n) (l : t≤e) : Visita d i e p q n := by
  obtain ⟨a,b,u⟩ := g
  have k := continua u (e-t)
  rw [Nat.add_sub_of_le l,show t-n+(e-t)=e-n by omega] at k
  exact ⟨a,by omega,k⟩

theorem bloque (g : Visita d i t p q n) (a : p≤3) (b : 0<q)
    (l : t≤d) (h : 0 < i) (v : i<2^d) :
    n+3*peso (t-n) i≤3*peso t i := by
  obtain ⟨f,r⟩ := interior l h v
  have u : iterar n (iterar t (rama d i p))=iterar t (rama d i q) := by
    rw [g.2.2,←sumar,Nat.sub_add_cancel g.2.1]
  rw [cuatro l,cuatro l] at u
  have j := salto f r g.1 a b u
  rw [←cuatro l,g.2.2] at j
  have s := suma (t-n) n (rama d i q)
  rw [Nat.sub_add_cancel g.2.1,inicial l,inicial (by omega : t-n≤d)] at s
  omega

theorem adelanto (g : Visita d i t p q n) (a : p≤3) (b : 0<q)
    (l : t≤d) (h : 0 < i) (v : i<2^d) : d<t+3*peso d i := by
  suffices f : ∀ e, t≤e → e≤d → e<t+3*peso e i from f d l le_rfl
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro u r
    have x := bloque (extiende g u) a b r h v
    have y := g.1
    have z := g.2.1
    by_cases j : t≤e-n
    · have := ih (e-n) (by omega) j (by omega)
      omega
    omega

theorem ordena (h : p≠q) (u : t≤d) (f : iterar j (rama d i q)=iterar t (rama d i p))
    (b : j≤t) : Visita d i t p q (t-j) := by
  have e : j≠t := by
    intro r
    rw [r] at f
    have z := continua f (d-t)
    rw [Nat.add_sub_of_le u] at z
    exact CodexBAvocetasLasDosVisitasAlCorte.distinta _ _ h z.symm
  exact ⟨by omega,by omega,by rwa [Nat.sub_sub_self b,eq_comm]⟩

theorem columnas (l : t≤d) (h : 0 < i) (v : i<2^d)
    (g : acierta t (numero 0 1 d i)=true) : d<t+3*peso d i := by
  have e : numero 0 1 d i=rama d i := by
    funext j
    simp [numero,CodexBTodasLasClasesEnCadaLinea.linea,rama,Nat.add_comm]
  rw [lectura,e] at g
  obtain ⟨k,a,_,f⟩ := g
  have z : 0 < izq k ∧ izq k≤3 ∧ 0<der k ∧ der k≤3 ∧ izq k≠der k := by
    unfold izq der
    split_ifs <;> omega
  obtain ⟨j,b,r⟩|⟨j,b,r⟩ := (puntas ..).mp f
  · exact adelanto (ordena z.2.2.2.2.symm l r b) z.2.2.2.1 z.1 l h v
  exact adelanto (ordena z.2.2.2.2 l r b) z.2.1 z.2.2.1 l h v

end CodexBAvocetasElAdelantoDelSegundoPar
#print axioms CodexBAvocetasElAdelantoDelSegundoPar.extiende
#print axioms CodexBAvocetasElAdelantoDelSegundoPar.bloque
#print axioms CodexBAvocetasElAdelantoDelSegundoPar.adelanto
#print axioms CodexBAvocetasElAdelantoDelSegundoPar.ordena
#print axioms CodexBAvocetasElAdelantoDelSegundoPar.columnas
