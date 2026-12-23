import CodexBSegundoReloj

/- Codex B · La cota del segundo reloj es exacta. En el extremo
   y con diferencia de pesos al menos dos, el empate equivale a
   pertenecer a la clase del 1. -/
namespace CodexBExtremoReloj
open Hienas Function Salidas Reinicios CodexBRelojCiclico CodexBCotaCiclo
open CodexBEncuentroReloj CodexBSegundoReloj CodexBDesfasesAcotados
open IgualdadIdentitaria
variable {d z x c s D : ℕ}

theorem despues (e : iterar d x=iterar d z) (i : ℕ) :
    brecha (d+i) x z=brecha d x z := by
  rw [brecha,Cota.sumaPeso,Cota.sumaPeso,e,Nat.dist_add_add_right]
  rfl

theorem tres : minimalPeriod C 1=3 := by
  have h : IsPeriodicPt C 3 1 := by decide
  apply ((Nat.dvd_prime Nat.prime_three).mp h.minimalPeriod_dvd).resolve_left
  rw [minimalPeriod_eq_one_iff_isFixedPt,IsFixedPt]
  decide

theorem raiz (h : Identicos z 1) :
    ∃ s, largo z s=3 ∧ H z s=2 ∧ W z s=1 := by
  obtain ⟨k,t⟩ := CodexBEntrada.llega CodexBCancelarTotal.uno h
  have a : final z (k+peso k z)=1 := (CodexBSaldoAtajo.mapa _ _).trans t
  refine ⟨k+peso k z,?_⟩
  rw [H,W,largo,a,tres]
  decide

theorem divisor (D c : ℕ) : c+2∣c*D ↔ c+2∣2*D := by
  have h : c+2∣c*D+2*D := by rw [←add_mul];exact dvd_mul_right _ _
  constructor
  · intro p
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub h p
  intro p
  simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h p

theorem precio_raiz (h : Identicos z 1) (e : iterar d x=iterar d z) (c : ℕ) :
    Empata z c x ↔ c+2∣2*brecha d x z := by
  obtain ⟨i,p,q,r⟩ := raiz h
  rw [CodexBSegundoReloj.criterio (by omega : 0<largo z i) e,costo,q,r,mul_one,
    add_comm 2 c,divisor]

theorem cota (v : 0<z) (e : iterar d x=iterar d z) (r : 0<brecha d x z)
    (t : 0<c) (h : Empata z c x) :
    c+2≤2*brecha d x z ∧ (c+2=2*brecha d x z → Identicos z 1) := by
  obtain ⟨s,p⟩ := hay_ciclo e r t h
  have f := limites v p r t ((CodexBSegundoReloj.criterio p e c).mp h)
  exact ⟨f.2.1,fun a=>extremo v p (f.2.2 a)⟩

theorem extremo_exacto (v : 0<z) (e : iterar d x=iterar d z) (t : 0<c)
    (p : c+2=2*brecha d x z) : Empata z c x ↔ Identicos z 1 := by
  refine ⟨fun h=>(cota v e (by omega) t h).2 p,fun g=>(precio_raiz g e c).mpr ?_⟩
  rw [p]

theorem todos (v : 0<z) : Pareja z x ↔ ∀ c, Empata z c x := by
  constructor
  · rintro ⟨i,h,w⟩ c
    refine ⟨i+peso i x,i+peso i z,?_,?_⟩
    · rw [CodexBSaldoAtajo.mapa,CodexBSaldoAtajo.mapa,h]
    rw [CodexBSaldoAtajo.cuenta,CodexBSaldoAtajo.cuenta,w]
  intro h
  obtain ⟨i,g⟩ := (solo_divisiones z x).mp (h 0)
  refine ⟨i,g,?_⟩
  by_contra a
  have k : 0<brecha i x z := by unfold brecha Nat.dist;omega
  have u := (cota v g k (Nat.succ_pos (2*brecha i x z)) (h _)).1
  omega

end CodexBExtremoReloj
#print axioms CodexBExtremoReloj.despues
#print axioms CodexBExtremoReloj.precio_raiz
#print axioms CodexBExtremoReloj.cota
#print axioms CodexBExtremoReloj.extremo_exacto
#print axioms CodexBExtremoReloj.todos
