import CodexBLecturaEnUnaSolaCola

/- Codex B · R265. Se elige primero q y el número fijo d
   de marcas que se van a leer. En un ancho común a todos
   los posibles períodos de hasta q^d, las marcas colapsan
   en una sola. Entonces el período no puede superar q. -/
namespace CodexBPrecioDelPeriodo
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBInduccionEnCincoLetras (Periodo repite)
open CodexBLecturaEnUnaSolaCola (Lee Hay periodo suficiente cola)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {q d b i j m n x : ℕ}
set_option maxHeartbeats 1450000

theorem reduce (f : Hay x b q d) (c : Periodo x (q^d))
    (v : ∀ k, 0<k → k≤q^d → k∣b) : Hay x b q 1 := by
  obtain ⟨g,s,a,h⟩ := f
  obtain ⟨t,r,l,u,k⟩ := c
  obtain ⟨j,rfl⟩ := v _ l u
  refine ⟨g,t+s,a,?_⟩
  rw [Function.iterate_add_apply]
  intro i m z
  have p (i n : ℕ) :
      U^[r*j*n] (U^[i] (U^[t] (U^[s] x)))=U^[i] (U^[t] (U^[s] x)) := by
    rw [←Function.iterate_add_apply U t s,←Function.iterate_add_apply U i (t+s)]
    have y : Function.IsPeriodicPt U r (U^[i+(t+s)] x) := repite k (by omega)
    exact (y.mul_const j).mul_const n
  apply cola h t i m
  intro k _
  have f := z 0 (by decide)
  rw [mul_zero] at f
  rw [p,p]
  exact f

theorem comun (p : Sitio x) (l : 0<d) (k : q^d≤b)
    (v : ∀ t, 0<t → t≤q^d → t∣b) : Hay x b q d ↔ Periodo x q := by
  refine ⟨fun h=>?_,fun h=>suficiente h _ l⟩
  have t := reduce h (periodo p h k) v
  have r : q^1≤b := (Nat.pow_le_pow_right (by
    obtain ⟨g,_,_,_⟩ := h
    exact Nat.zero_lt_of_lt (g 0).isLt) (show 1≤d from l)).trans k
  simpa only [pow_one] using periodo p t r

theorem exacto (p : Sitio x) (l : 0<d) :
    Hay x (q^d).factorial q d ↔ Periodo x q :=
  comun p l (Nat.self_le_factorial _) (fun _ t k=>Nat.dvd_factorial t k)

theorem siempre (p : Sitio x) (l : 0<d) :
    (∀ b, 0<b → Hay x b q d) ↔ Periodo x q :=
  ⟨fun h=>(exacto p l).mp (h _ (Nat.factorial_pos _)),fun h b _=>suficiente h b l⟩

theorem ancho_creciente (p : Sitio x) :
    (∀ B, ∃ b, B≤b ∧ Hay x b q d) → Periodo x (q^d) := by
  intro h
  obtain ⟨b,k,t⟩ := h (q^d)
  exact periodo p t k

end CodexBPrecioDelPeriodo
#print axioms CodexBPrecioDelPeriodo.reduce
#print axioms CodexBPrecioDelPeriodo.comun
#print axioms CodexBPrecioDelPeriodo.exacto
#print axioms CodexBPrecioDelPeriodo.siempre
#print axioms CodexBPrecioDelPeriodo.ancho_creciente

