import CodexBVentanaDeRutas

/- Codex B · Una fecha fija puede caer en medio de una pieza.
   Toda ruta larga contiene al menos uno de dos plazos contiguos. -/
namespace CodexBUmbralDeUnaRuta
open CodexBCuentaAmbosSentidos CodexBCubiertasDeFila CodexBVentanaDeRutas
open CodexBRecurrenciaDeUves CodexBCuentaEnUnaVuelta
open CodexBRutaAbierta (Ruta ultima)
open CodexBTextoDeUves (paso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {i n b x y r s u k m : ℕ} {P0 : ℕ → Prop}

def larga (n x : ℕ) := ∃ m, n≤m ∧ parte m x
def ilimitada (x : ℕ) := ∀ n, larga n x

theorem cruce (p : parte m x) (h : n≤m) : parte n x ∨ parte (n+1) x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases e : m=n
    · rw [e] at p;exact .inl p
    by_cases f : m=n+1
    · rw [f] at p;exact .inr p
    obtain ⟨i,z,r,a,t,u⟩ := p
    rcases ultima u with l|⟨d,y,j,_,_,g,v⟩
    · omega
    have b := CodexBRutaAbierta.ancho d
    exact ih j (by omega) ⟨i,y,r,a,t,g⟩ (by omega)

theorem alternativa : larga n x ↔ parte n x ∨ parte (n+1) x := by
  constructor
  · rintro ⟨m,h,p⟩;exact cruce p h
  rintro (p|p)
  · exact ⟨n,le_rfl,p⟩
  exact ⟨n+1,by omega,p⟩

theorem superior (h : k≤ancho n) (s : ℕ) :
    (ventana (larga n) s k).card≤6800*(secuencia 1 n+secuencia 1 (n+1)) := by
  have g : k≤ancho (n+1) := h.trans (by unfold ancho;gcongr;all_goals omega)
  have e : ventana (larga n) s k=ventana (parte n) s k ∪ ventana (parte (n+1)) s k := by
    ext t
    simp only [ventana,pertenece,alternativa,Finset.mem_union,and_or_left]
  rw [e,mul_add]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (caben h _) (caben g _))

theorem limite (h : k≤ancho n) (s : ℕ) :
    (ventana (larga n) s k).card≤802400*117^n := by
  refine (superior h s).trans ?_
  calc
    _ ≤ 6800*(117^n+117^(n+1)) := by
      gcongr <;> apply CodexBTechoDeLaCuenta.ida
    _ = _ := by ring

theorem incluye (n s k : ℕ) :
    ventana ilimitada s k ⊆ ventana (larga n) s k := by
  intro t h
  obtain ⟨u,v⟩ := pertenece.mp h
  exact pertenece.mpr ⟨u,v n⟩

theorem sin_tope (h : k≤ancho n) (s : ℕ) :
    (ventana ilimitada s k).card≤802400*117^n :=
  (Finset.card_le_card (incluye _ _ _)).trans (limite h s)

end CodexBUmbralDeUnaRuta
#print axioms CodexBUmbralDeUnaRuta.alternativa
#print axioms CodexBUmbralDeUnaRuta.superior
#print axioms CodexBUmbralDeUnaRuta.limite
#print axioms CodexBUmbralDeUnaRuta.sin_tope
