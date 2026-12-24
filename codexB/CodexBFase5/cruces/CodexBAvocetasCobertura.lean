import CodexBAvocetasDecision

/- Codex B · R653 · Avocetas. La sucesión de decisiones finitas que bastaría y el mínimo crecimiento que cualquier solución por esta vía debe permitir. -/
namespace CodexBAvocetasCobertura
open Salidas (iterar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasDecision
open CodexBAvocetasTramo (pared)
open CodexBPendientesImpares (Cita)
open CodexBIdentidad (shortcut)
open CodexBUnSoloColorQueSeProlongue (todos)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar

variable {a m L d q : ℕ}

theorem conjunto (c : 0<m) (g : Collatz) (a d n : ℕ) :
    ∃ q, ∀ i, 0 < i → i≤n → Juntas 0 q (numero a m d i) := by
  induction n with
  | zero => exact ⟨0,fun i h t=>by omega⟩
  | succ n ih =>
    obtain ⟨q,b⟩ := ih
    let v := numero a m d (n+1)
    have u (k : ℕ) : 0<v k := by
      unfold v numero CodexBTodasLasClasesEnCadaLinea.linea
      positivity
    obtain ⟨i,j,e⟩ := (shortcut ..).mp (todos g (u 0) (u 1))
    obtain ⟨r,s,f⟩ := (shortcut ..).mp (todos g (u 2) (u 3))
    refine ⟨q+i+j+r+s,fun k p t=>?_⟩
    rcases Nat.eq_or_lt_of_le t with l|l
    · subst k
      exact ⟨⟨i,by omega,j,by omega,e⟩,⟨r,by omega,s,by omega,f⟩⟩
    have h := b k p (by omega)
    exact ⟨amplia h.1 (by omega),amplia h.2 (by omega)⟩

theorem todos_los_niveles (c : 0<m) (g : Collatz) (a L d : ℕ) :
    ∃ q, tablero a m L d q=true := by
  obtain ⟨q,s⟩ := conjunto c g a d (2^d)
  exact ⟨q,(exacto ..).mpr (fun j p t=>⟨0,by omega,0,by decide,s _ (by omega) (by omega)⟩)⟩

theorem criterio (c : 0<m) (a L : ℕ) :
    Collatz ↔ ∀ H, ∃ d≥H, ∃ q, tablero a m L d q=true := by
  constructor
  · exact fun g H=>⟨H,le_rfl,todos_los_niveles c g a L H⟩
  intro f
  apply CodexBAvocetasParejas.basta (S:={0,1,2,3}) (a:=a) (L:=L) c (by simp)
  intro H
  obtain ⟨d,s,q,t⟩ := f H
  refine ⟨d,s,fun j p u=>?_⟩
  obtain ⟨i,v,k,r,w⟩ := (exacto ..).mp t j p u
  exact ⟨i,v,partida r w⟩

theorem necesario (c : 0<m) (a L : ℕ) :
    ∃ C H, ∀ d≥H, ∀ q, tablero a m L d q=true → 95*d<53*q+C := by
  obtain ⟨j,C,H,g,b⟩ := pared c a L
  refine ⟨C,H,fun d z q v=>?_⟩
  obtain ⟨u,f⟩ := b d z
  obtain ⟨i,t,k,_,r⟩ := (exacto ..).mp v j g u
  exact lt_of_not_ge (fun e=>f i t (k+1) (by omega) q e r.1)

theorem fracasa (c : 0<m) (a L B : ℕ) :
    ∃ H, ∀ d≥H, tablero a m L d (d+B)=false := by
  obtain ⟨C,H,g⟩ := necesario c a L
  refine ⟨H+C+53*B,fun d z=>Bool.eq_false_iff.mpr (fun e=>?_)⟩
  have u := g d (by omega) (d+B) e
  omega

end CodexBAvocetasCobertura
#print axioms CodexBAvocetasCobertura.conjunto
#print axioms CodexBAvocetasCobertura.todos_los_niveles
#print axioms CodexBAvocetasCobertura.criterio
#print axioms CodexBAvocetasCobertura.necesario
#print axioms CodexBAvocetasCobertura.fracasa
