import CodexBComponenteIlimitada

/- Codex B · El recuento exacto vale en cualquier vuelta de
   la misma longitud. Una cota inferior procede del plazo exacto. -/
namespace CodexBEscalaRealDeRutas
open CodexBVentanaDeRutas CodexBUmbralDeUnaRuta CodexBCuentaEnUnaVuelta
open CodexBCuentaAmbosSentidos CodexBRecurrenciaDeUves
open CodexBCambioDeBase (binario)
variable {s k x b n : ℕ} {P0 : ℕ → Prop}

theorem vuelta (a : 0<b)
    (e : ∀ {x y : ℕ}, x ≡ y [MOD b] → (P0 x ↔ P0 y)) (s : ℕ) :
    (ventana P0 s b).card=(conjunto P0 b).card := by
  apply Nat.le_antisymm (traslada a le_rfl e s)
  let t := b-s%b
  have u : (s+t)%b=0 := by
    rw [Nat.add_mod,show t%b=(b-s%b)%b from rfl,Nat.add_mod_mod,
      Nat.add_sub_of_le (Nat.mod_lt _ a).le,Nat.mod_self]
  have f : ventana (fun i=>P0 (s+i)) t b=conjunto P0 b := by
    ext x
    simp only [ventana,pertenece,←add_assoc]
    have g : s+t+x ≡ x [MOD b] := by
      change (s+t+x)%b=x%b
      rw [Nat.add_mod,u,zero_add,Nat.mod_mod]
    rw [e g]
  rw [←f]
  exact traslada a le_rfl (fun g=>e (g.add_left s)) t

theorem completa (s n : ℕ) : (ventana (parte n) s (ancho n)).card=
    6800*secuencia 1 n := by
  rw [vuelta (by unfold ancho;positivity) ida_fija]
  simpa only [ancho,binario,mul_one] using salida n 1

theorem dos_cotas (s n : ℕ) :
    6800*secuencia 1 n≤(ventana (larga n) s (ancho n)).card ∧
    (ventana (larga n) s (ancho n)).card≤6800*(secuencia 1 n+secuencia 1 (n+1)) := by
  refine ⟨?_,superior le_rfl s⟩
  rw [←completa s n]
  apply Finset.card_le_card
  intro x h
  obtain ⟨l,u⟩ := pertenece.mp h
  exact pertenece.mpr ⟨l,n,le_rfl,u⟩

end CodexBEscalaRealDeRutas
#print axioms CodexBEscalaRealDeRutas.vuelta
#print axioms CodexBEscalaRealDeRutas.completa
#print axioms CodexBEscalaRealDeRutas.dos_cotas
