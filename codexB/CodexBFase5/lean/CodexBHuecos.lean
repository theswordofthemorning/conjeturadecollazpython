import CodexBFilasDescenso

/- Codex B · Basta una llegada real a 1 en intervalos acotados.
   Incluso si sólo se pide en grupos de filas ya dotados de un
   descenso común arbitrariamente fuerte, la pregunta es completa. -/
namespace CodexBHuecos
open Salidas Reinicios CodexBFilasEnteras CodexBFilasDescenso
open CodexBIdentidad IgualdadIdentitaria CodexBSincronia CodexBHojaFija
variable {x m r L t d w y : ℕ}

def HayRaiz (m L t : ℕ) :=
  ∃ i≤L, ∃ r<m, LlegaA1 (r+m*(t+i))

theorem igual (g : Filas m L t d w (iterar d x)) (h : HayRaiz m L t) :
    LlegaA1 x := by
  obtain ⟨i,l,r,a,b⟩ := h
  exact (llega_a_1_iff _).mpr (identicos_trans (origen g l a) ((llega_a_1_iff _).mp b))

theorem contrario (p : 0<x) (h : ¬LlegaA1 x) (u : 0<m) (L B b : ℕ) :
    ∃ t>B, ∃ d w, 2*w+b<d ∧ Filas m L t d w (iterar d x) ∧ ¬HayRaiz m L t := by
  obtain ⟨W,f⟩ := fase p u L B b
  obtain ⟨H,g⟩ := f W le_rfl
  obtain ⟨t,a,l,v⟩ := g H le_rfl
  exact ⟨t,a,H,W,l,v,fun e=>h (igual v e)⟩

theorem sin_huecos (u : 0<m) : Collatz ↔ ∃ L B, ∀ t>B, HayRaiz m L t := by
  constructor
  · exact fun c=>⟨0,0,fun t l=>⟨0,le_rfl,0,u,c _ (by rw [zero_add,add_zero];exact Nat.mul_pos u l)⟩⟩
  rintro ⟨L,B,f⟩ x p
  by_contra h
  obtain ⟨t,g,_,_,_,_,a⟩ := contrario p h u L B 0
  exact a (f _ g)

theorem uno (a : r<m) :
    Collatz ↔ ∃ L B, ∀ t>B, ∃ i≤L, LlegaA1 (r+m*(t+i)) := by
  constructor
  · intro c
    refine ⟨0,0,fun t l=>⟨0,le_rfl,c _ ?_⟩⟩
    have := Nat.mul_pos (show 0<m by omega) l
    rw [add_zero];omega
  rintro ⟨L,B,f⟩
  refine (sin_huecos (by omega : 0<m)).mpr ⟨L,B,fun t l=>?_⟩
  obtain ⟨i,e,g⟩ := f t l
  exact ⟨i,e,r,a,g⟩

theorem solo_filas (u : 0<m) (b : ℕ) :
    Collatz ↔ ∃ L B W, ∀ w≥W, ∃ H, ∀ d≥H, 2*w+b<d →
      ∀ t>B, ∀ y, Filas m L t d w y → HayRaiz m L t := by
  constructor
  · intro c
    obtain ⟨L,B,f⟩ := (sin_huecos u).mp c
    exact ⟨L,B,0,fun _ _=>⟨0,fun _ _ _ t l _ _=>f t l⟩⟩
  rintro ⟨L,B,W,f⟩ x p
  obtain ⟨V,g⟩ := fase p u L B b
  let w := max W V
  obtain ⟨H,q⟩ := f w (le_max_left _ _)
  obtain ⟨A,v⟩ := g w (le_max_right _ _)
  let d := max H A
  obtain ⟨t,s,l,h⟩ := v d (le_max_right _ _)
  exact igual h (q d (le_max_left _ _) l t s _ h)

theorem una_fecha (u : 0<m) :
    Collatz ↔ ∃ L B, ∀ R, ∃ w≥R, ∀ E, ∃ d≥E, ∀ t>B, ∀ y,
      Filas m L t d w y → HayRaiz m L t := by
  constructor
  · intro c
    obtain ⟨L,B,f⟩ := (sin_huecos u).mp c
    exact ⟨L,B,fun R=>⟨R,le_rfl,fun E=>⟨E,le_rfl,fun t l _ _=>f t l⟩⟩⟩
  rintro ⟨L,B,f⟩ x p
  obtain ⟨W,g⟩ := fase p u L B 0
  obtain ⟨w,v,h⟩ := f W
  obtain ⟨H,q⟩ := g w v
  obtain ⟨d,l,a⟩ := h H
  obtain ⟨t,s,_,e⟩ := q d l
  exact igual e (a t s _ e)

end CodexBHuecos

#print axioms CodexBHuecos.contrario
#print axioms CodexBHuecos.sin_huecos
#print axioms CodexBHuecos.uno
#print axioms CodexBHuecos.solo_filas
#print axioms CodexBHuecos.una_fecha

