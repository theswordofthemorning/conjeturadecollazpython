import CodexBAvocetasUnaIdentidadInfinitaEquivaleAUnCuadroFinito

/- Codex B · R2102 · Avocetas. Una regla del punto inferior basta tras
trasladar el origen. De un punto superior con fallos cofinales quedan
fallos arbitrariamente lejos después de toda traslación compatible. -/
namespace CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro crece)

def Todos (x J U : ℕ) := ∀q,∃k,Dentro (x+modulo J U*q) J k

def Huecos (x J U : ℕ) := ∀b,∃q≥b,∀k,¬Dentro (x+modulo J U*q) J k

variable {x j J H u U V M : ℕ}

theorem divide (a : j≤J) (c : u≤U) : modulo j u ∣ modulo J U :=
  Nat.mul_dvd_mul (pow_dvd_pow 2 a) (pow_dvd_pow 3 c)

theorem positivo (h : Unica x j u) (a : j≤J) (c : u≤U)
    (m : modulo j u ∣ M) : Unica (x+M) J U := by
  obtain ⟨p,rfl⟩ := m
  obtain ⟨s,e⟩ := divide a c
  obtain ⟨d,l,k,y,B,g⟩ := h
  refine ⟨d,l.trans a,k,y+B*p,B*s,fun q=>?_⟩
  rw [e,add_assoc,add_assoc, Nat.mul_assoc B,Nat.mul_assoc (modulo j u),
    ← Nat.mul_add,← Nat.mul_add]
  exact g (p+s*q)

theorem negativo (h : Huecos x H V) (a : J≤H) (c : U≤V)
    (m : modulo J U ∣ M) : Huecos (x+M) J U := by
  obtain ⟨p,rfl⟩ := m
  obtain ⟨s,e⟩ := divide a c
  have b : 0 < s := by
    have l : 0 < modulo J U*s := by rw [←e]; unfold modulo; positivity
    exact Nat.pos_of_mul_pos_left l
  intro B
  obtain ⟨q,t,v⟩ := h (p+B)
  have w : q≤s*q := Nat.le_mul_of_pos_left _ b
  refine ⟨s*q-p,by omega,fun k z=>v k ?_⟩
  rw [add_assoc,←Nat.mul_add,Nat.add_sub_of_le (by omega : p≤s*q),
    ← Nat.mul_assoc,←e] at z
  exact crece z a le_rfl

theorem unica_todos (h : Unica x J U) : Todos x J U := by
  obtain ⟨d,l,k,y,B,g⟩ := h
  exact fun q=>⟨k,d,l,k,le_rfl,y+B*q,(g q).2⟩

theorem incompatibles (h : Huecos x J U) : ¬Todos x J U := by
  intro g
  obtain ⟨q,_,b⟩ := h 0
  obtain ⟨k,v⟩ := g q
  exact b k v

end CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion
#print axioms CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion.divide
#print axioms CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion.positivo
#print axioms CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion.negativo
#print axioms CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion.unica_todos
#print axioms CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion.incompatibles
