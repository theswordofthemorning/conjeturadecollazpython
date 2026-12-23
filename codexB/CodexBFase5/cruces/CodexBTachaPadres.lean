import CodexBDensidadBloques
import CodexBCincoDescartes

/- Codex B · Una sola prueba para los 6800 padres simultáneamente.
   El mismo parámetro y la misma fecha en todo el intervalo cerrado.
   Los k bits se fijan en el parámetro, no en el origen. -/
namespace CodexBTachaPadres
open Salidas Reinicios CodexBIdentidad IgualdadIdentitaria
open CodexBGaoEnBloque CodexBCuentaBloques CodexBDensidadBloques
open CodexBCincoDescartes CodexBTrazo Finset Filter Topology
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {t k r : ℕ}

theorem padres : QuinceMenos.pendientes.length=6800 ∧
    ∀ r∈QuinceMenos.pendientes, 0<r ∧ r<589824 := by
  refine ⟨QuinceMenos.cuenta,?_⟩
  have h : QuinceMenos.pendientes.all (fun i=>decide (0 < i ∧ i<589824))=true := by
    decide +kernel
  exact fun x e=>of_decide_eq_true (List.all_eq_true.mp h x e)

theorem inicio (g : Fila 589824 (16+k) t) : 0<t := by
  by_contra! e
  have a := (g 1 (by decide)).1
  rw [Nat.eq_zero_of_le_zero e,mul_zero,zero_add] at a
  have b (d : ℕ) : iterar d 0=0 := by induction d <;> trivial
  have c (d : ℕ) : iterar d 1=1 ∨ iterar d 1=2 := by
    induction d with
    | zero => exact .inl rfl
    | succ d ih =>
      rw [CodexBVisita.paso]
      rcases ih with h|h <;> rw [h] <;> decide
  rw [b] at a
  have := c (16+k)
  omega

theorem extremos (g : Fila 589824 (16+k) t) :
    CodexBMismoPaso.Igual k (9*(t+1)) (9*t) := by
  have a (x : ℕ) : Trazo 16 0 (589824*x) (9*x) := by
    rw [show 589824*x=2^16*(9*x) by ring]
    exact (nulo _).mpr rfl
  have e := g 589824 le_rfl
  rw [show 589824*t+589824=589824*(t+1) by ring,CodexBMismoPaso.Igual,
    sumar,sumar,Cota.sumaPeso,Cota.sumaPeso,(a t).1,(a (t+1)).1,
    (a t).2,(a (t+1)).2,zero_add,zero_add] at e
  exact e

theorem tacha (g : Fila 589824 (16+k) t) (a : 0<r) (b : r≤589824) :
    Descarta (r+589824*t) (9*t) := by
  have l := inicio g
  refine descarta (by omega) (by omega) ((shortcut _ _).mpr ⟨16+k,k,?_⟩)
  rw [add_comm r,(g r b).1,sumar,show 589824*t=2^16*(9*t) by ring,
      CodexBEsquivaPunto.parte]

theorem todos (g : t∈bien 9 16 k) :
    0<t ∧ ∃ z w, ∀ q, ∀ r∈QuinceMenos.pendientes,
      Trazo (16+k) w (r+589824*(t+2^k*q)) (z+3^w*(9*q)) ∧
      Descarta (r+589824*(t+2^k*q)) (9*(t+2^k*q)) := by
  have h := (mem_filter.mp g).2
  obtain ⟨z,w,f⟩ := fija h
  refine ⟨inicio h,z,w,fun q r e=>?_⟩
  obtain ⟨a,b⟩ := padres.2 r e
  exact ⟨by rw [add_comm r];exact f q r b.le,tacha (traslada h q) a b.le⟩

theorem limite : Tendsto (fun k=>((bien 9 16 k).card:ℝ)/2^k) atTop (𝓝 1) :=
  CodexBDensidadBloques.todo

end CodexBTachaPadres
#print axioms CodexBTachaPadres.padres
#print axioms CodexBTachaPadres.inicio
#print axioms CodexBTachaPadres.extremos
#print axioms CodexBTachaPadres.tacha
#print axioms CodexBTachaPadres.todos
#print axioms CodexBTachaPadres.limite
