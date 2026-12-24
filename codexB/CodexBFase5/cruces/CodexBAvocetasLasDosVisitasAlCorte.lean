import CodexBAvocetasVeintitresColumnasCadaVuelta

/- Codex B · R1055 · Avocetas. Al plazo de la altura se pueden llevar ambos relojes mayores al corte. Las visitas de las dos llegadas encajan en un mismo final de la palabra de paridades. -/
namespace CodexBAvocetasLasDosVisitasAlCorte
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

def rama (d i p : ℕ) := i+2^d*p
def fin (w y p : ℕ) := y+3^w*p
def Salto (d i p q n : ℕ) :=
  0<n ∧ n≤d ∧ iterar d (rama d i p)=iterar (d-n) (rama d i q)
def Reparto (p q r s : ℕ) :=
  p≤3 ∧ q≤3 ∧ r≤3 ∧ s≤3 ∧ p≠q ∧ p≠r ∧ p≠s ∧ q≠r ∧ q≠s ∧ r≠s

structure Caso (d i p q r s n m : ℕ) : Prop where
  reparto : Reparto p q r s
  orden : m≤n
  largo : Salto d i p q n
  corto : Salto d i r s m

theorem llega (d i p : ℕ) : iterar d (rama d i p)=fin (peso d i) (iterar d i) p :=
  (alzar ..).1

theorem distinta (d i : ℕ) (h : p≠q) :
    iterar d (rama d i p)≠iterar d (rama d i q) := by
  rw [llega,llega]
  unfold fin
  exact fun g=>h (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel g))

theorem uno (l : t≤d) (h : p≠q) (g : iterar t (rama d i q)=iterar d (rama d i p)) :
    Salto d i p q (d-t) := by
  have a : t≠d := by rintro rfl;exact distinta _ _ h g.symm
  exact ⟨by omega,by omega,by rwa [Nat.sub_sub_self l,eq_comm]⟩

theorem orienta (h : p≠q) (g : Cita d (rama d i p) (rama d i q)) :
    ∃ a b n, (a=p ∧ b=q ∨ a=q ∧ b=p) ∧ Salto d i a b n := by
  rcases (puntas ..).mp g with ⟨t,l,u⟩|⟨t,l,u⟩
  · exact ⟨q,p,_,.inr ⟨rfl,rfl⟩,uno l h.symm u⟩
  exact ⟨p,q,_,.inl ⟨rfl,rfl⟩,uno l h u⟩

theorem ordena (g : acierta d (numero 0 1 d i)=true) :
    ∃ p q r s n m, Caso d i p q r s n m := by
  have h : numero 0 1 d i=rama d i := by
    funext j
    simp [numero,CodexBTodasLasClasesEnCadaLinea.linea,rama,Nat.add_comm]
  rw [lectura,h] at g
  obtain ⟨k,a,b,c⟩ := g
  have t : Reparto 0 (k+1) (izq k) (der k) := by
    unfold Reparto izq der
    split_ifs <;> omega
  obtain ⟨p,q,n,x,f⟩ := orienta t.2.2.2.2.1 b
  obtain ⟨r,s,m,y,u⟩ := orienta t.2.2.2.2.2.2.2.2.2 c
  unfold Reparto at t
  rcases le_total m n with l|l
  · exact ⟨p,q,r,s,n,m,by unfold Reparto;omega,l,f,u⟩
  exact ⟨r,s,p,q,m,n,by unfold Reparto;omega,l,u,f⟩

end CodexBAvocetasLasDosVisitasAlCorte
#print axioms CodexBAvocetasLasDosVisitasAlCorte.llega
#print axioms CodexBAvocetasLasDosVisitasAlCorte.distinta
#print axioms CodexBAvocetasLasDosVisitasAlCorte.uno
#print axioms CodexBAvocetasLasDosVisitasAlCorte.orienta
#print axioms CodexBAvocetasLasDosVisitasAlCorte.ordena
