import CodexBAvocetasElPesoUnoSeResuelveEnSeis

/- Codex B · R1024 · Avocetas. Un acierto en cada par de columnas consecutivas cubre sin huecos seis niveles más abajo, con un aumento explícito de plazo. La dirección opuesta requiere un nivel. -/
namespace CodexBAvocetasDeUnaParejaATodoElPiso
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Cuatro Juntas izq der)
open CodexBAvocetasDecision (tablero Cubre acierta lectura exacto)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (amplia)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u w x y z q m : ℕ} {v g : Cuatro}
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasCincoNivelesDeMargen (Imagen reproduce)
open CodexBAvocetasTransportarLosCuatroRelojes (columna normal llega mas aumenta conserva)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (ensaya vecina)

theorem sin_huecos (d q : ℕ) :
    tablero 0 1 0 d q=true ↔ ∀ i, 0 < i → i < 2^d → acierta q (columna d i)=true := by
  rw [exacto,Cubre]
  simp only [add_zero,normal,lectura,Nat.le_zero,exists_eq_left]

theorem todas (l : tablero 0 1 1 (d+6) q=true) :
    tablero 0 1 0 d (max q 6+d)=true := by
  apply (sin_huecos ..).mpr
  intro i p t
  have f : Firma d i (peso d i) (iterar d i) := ⟨t,rfl,rfl⟩
  have h : peso d i≠0 := by
    intro b
    rw [b] at f
    have := nulo f
    omega
  by_cases a : peso d i=1
  · rw [a] at f
    exact mas (ensaya f p) (by omega)
  exact mas (vecina f (by omega) l) (by omega)

theorem dobla (h : acierta q (columna d i)=true) :
    acierta (q+1) (columna (d+1) (2*i))=true := by
  refine llega (m:=0) h (fun p=>?_)
  rw [iterar,iterar,iterar,columna,columna,pow_succ',mul_assoc,←mul_add,
    Salidas.paso _ (.inl rfl)]

theorem corte (p : 0<j) (t : j+1<2^(d+1)) :
    ∃ i, 0 < i ∧ i < 2^d ∧ ∃ b≤1, j+b=2*i := by
  rw [pow_succ] at t
  exact ⟨(j+1)/2,by omega,by omega,j%2,by omega,by omega⟩

theorem ida (l : tablero 0 1 0 d q=true) : tablero 0 1 1 (d+1) (q+1)=true := by
  apply (exacto ..).mpr
  intro j p t
  obtain ⟨i,u,e,b,r,m⟩ := corte p t
  refine ⟨b,r,?_⟩
  rw [m,normal]
  exact (lectura ..).mp (dobla ((sin_huecos ..).mp l i u e))

theorem recupera (h : ∀ H, ∃ d≥H, ∃ q, tablero 0 1 1 d q=true) :
    ∀ H, ∃ d≥H, ∃ q, tablero 0 1 0 d q=true := by
  intro H
  obtain ⟨n,l,q,t⟩ := h (H+6)
  rw [show n=n-6+6 by omega] at t
  exact ⟨n-6,by omega,_,todas t⟩

end CodexBAvocetasDeUnaParejaATodoElPiso
#print axioms CodexBAvocetasDeUnaParejaATodoElPiso.sin_huecos
#print axioms CodexBAvocetasDeUnaParejaATodoElPiso.todas
#print axioms CodexBAvocetasDeUnaParejaATodoElPiso.dobla
#print axioms CodexBAvocetasDeUnaParejaATodoElPiso.corte
#print axioms CodexBAvocetasDeUnaParejaATodoElPiso.ida
#print axioms CodexBAvocetasDeUnaParejaATodoElPiso.recupera
