import CodexBRedFuncional

/- Codex B · En la clase de 1 hay un solo sumidero en la red
   funcional. Se identifica también su padre, fecha y punto. -/
namespace CodexBSumidero159
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBVisitaElegida
open CodexBEntradaDeTodos
open CodexBUnaSalida
open CodexBRedFuncional (Reunion)
open IgualdadIdentitaria (Identicos Collatz)
variable {w x y j z : ℕ}
set_option maxHeartbeats 160000000
set_option maxRecDepth 90000

theorem criba : QuinceMenos.pendientes.all
    (fun r=>decide (r=159 ∨ 2 < iterar 35 r))=true := by decide +kernel

theorem datos : viajero 159 ∧ 2 < iterar 34 159 ∧ iterar 35 159=2 ∧
    iterar 36 159=1 ∧ iterar 37 159=2 := by unfold viajero;decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem cola (e : iterar j x≤2) {k : ℕ} (h : j≤k) : iterar k x≤2 := by
  induction k, h using Nat.le_induction with
  | base => exact e
  | succ k _ ih => rw [CodexBVisita.paso,T];split <;> omega

theorem menor (p : viajero w) (e : iterar 35 w≤2) : w=159 := by
  have h : 11≤peso 35 w := by
    rw [show 35=16+19 by rfl,Cota.sumaPeso]
    exact (CodexBPrecioDeTres.peso_padre p).trans (Nat.le_add_right _ _)
  have f := (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<3) h)).trans
    ((BasesPadres.cota 35 w).trans (Nat.mul_le_mul_left _ e))
  rw [viajero,Nat.mod_eq_of_lt (by omega : w<589824)] at p
  exact (of_decide_eq_true (List.all_eq_true.mp criba w p)).resolve_right e.not_gt

theorem temprana (p : viajero w) (g : j≤35) (e : iterar j w≤2) : w=159 ∧ j=35 := by
  have r := menor p (cola e g)
  refine ⟨r,?_⟩
  by_contra! f
  subst w
  exact datos.2.1.not_ge (cola e (by omega))

theorem dos : Gana 159 35 2 := by
  refine ⟨datos.1,by decide,datos.2.2.1,?_,?_,?_⟩
  · intro a k p e
    by_contra! t
    have := (temprana p t.le e.le).2
    omega
  · intro a p e
    rw [(temprana p le_rfl e.le).1]
  intro a p e _
  exact (temprana p le_rfl e.le).1.ge

theorem desde_dos (p : viajero w) (e : iterar j w=1) :
    ∃ k, j=k+1 ∧ iterar k w=2 := by
  cases j with
  | zero => rw [iterar] at e;have := grande p;omega
  | succ k =>
    rw [CodexBVisita.paso,T] at e
    exact ⟨k,rfl,by split at e <;> omega⟩

theorem unico (p : viajero w) (e : iterar 36 w=1) : w=159 := by
  obtain ⟨k,d,g⟩ := desde_dos p e
  exact (temprana p (by omega) g.le).1

theorem uno : Gana 159 36 1 := by
  refine ⟨datos.1,by decide,datos.2.2.2.1,?_,?_,?_⟩
  · intro a j p e
    obtain ⟨k,d,g⟩ := desde_dos p e
    have := dos.fecha a k p g
    omega
  · intro a p e
    rw [unico p e]
  intro a p e _
  exact (unico p e).ge

theorem fechas : corte 159=37 ∧ cita 159=35 ∧ sigue 159=159 := by
  have f : corte 159=37 := by
    have := anterior uno
    have h : ¬37<corte 159 := by
      intro q
      have g := dentro.mpr q
      rw [datos.2.2.2.2] at g
      have := (CodexBVisitaElegida.unico g dos).2
      omega
    omega
  have e : punta 159=2 := by rw [punta,f,datos.2.2.2.2]
  exact ⟨f,by rw [cita,e];exact (ganador dos).2,by rw [sigue,e];exact (ganador dos).1⟩

theorem fijo (n : ℕ) : sigue^[n] 159=159 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fechas.2.2]

theorem llegada (p : 0<x) : Identicos x 1 ↔ ∃ n, sigue^[n] (proyecta x)=159 := by
  rw [CodexBRedFuncional.exacta p (by decide),(ganador uno).1]
  constructor
  · rintro ⟨n,m,e⟩
    exact ⟨n,e.trans (fijo m)⟩
  exact fun ⟨n,e⟩=>⟨n,0,e⟩

theorem collatz : Collatz ↔ ∀ w, viajero w → ∃ n, sigue^[n] w=159 := by
  rw [CodexBRedFuncional.collatz,(ganador uno).1]
  exact ⟨fun h w p=>by obtain ⟨n,m,e⟩ := h w p;exact ⟨n,e.trans (fijo m)⟩,
    fun h w p=>by obtain ⟨n,e⟩ := h w p;exact ⟨n,0,e⟩⟩

end CodexBSumidero159
#print axioms CodexBSumidero159.criba
#print axioms CodexBSumidero159.temprana
#print axioms CodexBSumidero159.dos
#print axioms CodexBSumidero159.uno
#print axioms CodexBSumidero159.fechas
#print axioms CodexBSumidero159.fijo
#print axioms CodexBSumidero159.llegada
#print axioms CodexBSumidero159.collatz
