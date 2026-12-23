import CodexBUmbralExacto

/- Codex B · Si una clase de partida depende de m, para transportar
   una preimagen de profundidad j bastan j tritos extra en la llegada.
   No se necesita una cota para el viajero que se transporta. -/
namespace CodexBRetrocesoDeUnaClase
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero)
open CodexBVentanaPorCortes (visto)
open CodexBCorteDeLaRed (libre)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {m x y z r i d : ℕ}

theorem preimagen (e : T x ≡ z [MOD 3*m]) :
    ∃ y, T y=z ∧ x ≡ y [MOD m] := by
  rcases Nat.mod_two_eq_zero_or_one x with l|l
  · refine ⟨2*z,by rw [T,ite_eq_left (by omega)];omega,?_⟩
    have h := (e.of_dvd (dvd_mul_left m 3)).mul_left 2
    rwa [show 2*T x=x by rw [T,ite_eq_left l];omega] at h
  have u : T x%3=z%3 := e.of_dvd (dvd_mul_right 3 m)
  have a : z%3=2 := by rw [T,ite_eq_right (by omega)] at u;omega
  refine ⟨(2*z-1)/3,by rw [T,ite_eq_right (by omega)];omega,?_⟩
  have t := e.mul_left 2
  rw [show 2*T x=3*x+1 by rw [T,ite_eq_right (by omega)];omega,
    show 2*z=3*((2*z-1)/3)+1 by omega] at t
  exact Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ)≠0) (t.add_right_cancel' 1)

theorem levanta (e : iterar i x ≡ z [MOD 3^i*m]) :
    ∃ y, iterar i y=z ∧ x ≡ y [MOD m] := by
  induction i generalizing x z with
  | zero =>
    rw [iterar,pow_zero,one_mul] at e
    exact ⟨z,by rw [iterar],e⟩
  | succ i ih =>
    rw [sumar,iterar,iterar,pow_succ',mul_assoc] at e
    obtain ⟨u,a,b⟩ := preimagen e
    obtain ⟨w,h,g⟩ := ih b
    exact ⟨w,by rw [sumar,h,iterar,iterar,a],g⟩

theorem permanece (c : libre d z) (l : r+1≥d) (e : y ≡ z [MOD 3^r*589824]) :
    libre d y := by
  intro w p i f
  by_contra! h
  have t : iterar i w ≡ z [MOD 3^i*589824] := by
    rw [f]
    exact e.of_dvd (Nat.mul_dvd_mul_right (pow_dvd_pow 3 (by omega : i≤ r)) _)
  obtain ⟨u,g,a⟩ := levanta t
  have b : viajero u := by rw [viajero,←show w%589824=u%589824 from a];exact p
  exact h.not_ge (c _ b _ g)

theorem libre_iff : libre d z ↔ ¬visto d z := by
  constructor
  · rintro c ⟨w,p,i,l,e⟩
    exact l.not_ge (c w p i e)
  intro h w p i e
  exact le_of_not_gt fun l=>h ⟨w,p,i,l,e⟩

end CodexBRetrocesoDeUnaClase
#print axioms CodexBRetrocesoDeUnaClase.levanta
#print axioms CodexBRetrocesoDeUnaClase.permanece
