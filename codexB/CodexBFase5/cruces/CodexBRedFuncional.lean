import CodexBUnaSalida

/- Codex B · Una arista saliente por viajero basta para todos
   los encuentros. Cada lado de una V se simula sin dilatación. -/
namespace CodexBRedFuncional
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBEntradaDeTodos
open CodexBUnaSalida
open IgualdadIdentitaria (Identicos Collatz identicos_trans identicos_symm identicos_refl llega_a_1_iff)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y w z i j : ℕ}
set_option maxHeartbeats 1000000

def Reunion (w z : ℕ) := ∃ m n, sigue^[m] w=sigue^[n] z

theorem recorre (p : 0<x) (i : ℕ) :
    ∃ m ≤ i, sigue^[m] (proyecta x)=proyecta (iterar i x) := by
  induction i with
  | zero => exact ⟨0,le_rfl,by rw [iterar];rfl⟩
  | succ i ih =>
    obtain ⟨m,b,f⟩ := ih
    rw [CodexBVisita.paso]
    rcases paso (show 0 < iterar i x from BasesPadres.positivo _ _ p) with g|g
    · exact ⟨m,by omega,f.trans g.symm⟩
    exact ⟨m+1,by omega,by rw [Function.iterate_succ_apply',f,g]⟩

theorem reduce (p : 0<x) (q : 0<y) (h : iterar i x = iterar j y) :
    ∃ m ≤ i, ∃ n≤j, sigue^[m] (proyecta x)=sigue^[n] (proyecta y) := by
  obtain ⟨m,b,f⟩ := recorre p i
  obtain ⟨n,c,g⟩ := recorre q j
  exact ⟨m,b,n,c,by rw [f,g,h]⟩

theorem arista (p : viajero w) (q : viajero z) (h : iterar i w = iterar j z) :
    ∃ m ≤ i, ∃ n≤j, sigue^[m] w=sigue^[n] z := by
  have := grande p
  have := grande q
  simpa only [propio p,propio q] using reduce (by omega) (by omega) h

theorem mantiene (p : viajero w) (m : ℕ) :
    viajero (sigue^[m] w) ∧ Identicos w (sigue^[m] w) := by
  induction m with
  | zero => exact ⟨p,identicos_refl _⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(enlaza ih.1).1,identicos_trans ih.2 (misma ih.1)⟩

theorem conserva (p : viajero w) (q : viajero z) (h : Reunion w z) : Identicos w z := by
  obtain ⟨m,n,g⟩ := h
  have f := (mantiene p m).2
  rw [g] at f
  exact identicos_trans f (identicos_symm (mantiene q n).2)

theorem exacta (p : 0<x) (q : 0<y) :
    Identicos x y ↔ Reunion (proyecta x) (proyecta y) := by
  constructor
  · intro h
    obtain ⟨i,j,g⟩ := (CodexBIdentidad.shortcut _ _).mp h
    obtain ⟨m,_,n,_,e⟩ := reduce p q g
    exact ⟨m,n,e⟩
  intro h
  obtain ⟨a,b⟩ := destino p
  obtain ⟨c,d⟩ := destino q
  exact identicos_trans b (identicos_trans (conserva a c h) (identicos_symm d))

theorem colapso (p : viajero w) (q : viajero z) :
    CodexBRedDePlazo.grupo 45 w z ↔ Reunion w z := by
  have := grande p
  have := grande q
  rw [CodexBUmbralExacto.identidad p q,exacta (by omega) (by omega),propio p,propio q]

theorem collatz : Collatz ↔ ∀ w, viajero w → Reunion w (proyecta 1) := by
  constructor
  · intro h w p
    have := grande p
    rw [←propio p,←exacta (by omega) (by decide)]
    exact (llega_a_1_iff w).mp (h _ (by omega))
  intro h x p
  exact (llega_a_1_iff x).mpr ((exacta p (by decide)).mpr (h _ (destino p).1))

end CodexBRedFuncional
#print axioms CodexBRedFuncional.recorre
#print axioms CodexBRedFuncional.reduce
#print axioms CodexBRedFuncional.arista
#print axioms CodexBRedFuncional.mantiene
#print axioms CodexBRedFuncional.exacta
#print axioms CodexBRedFuncional.colapso
#print axioms CodexBRedFuncional.collatz
