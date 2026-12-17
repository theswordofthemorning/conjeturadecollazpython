/- Certificado finito de aislamiento en fecha cero.
   Para excluir rutas se permite incluso la mitad vertical libre. -/
import HojasMinimo
namespace PisoMinimo
open Salidas VecinasPrefijo TerminalesHuella InduccionImpares RedHuellas
variable {a b s m v L d x y : Nat} {P : Nat → Bool}

def posible (P : Nat → Bool) (m : Nat) : Nat → Nat → Bool
  | 0, a => decide (m≤a)
  | k+1, a => decide (m≤a) && (P a || posible P m k (a/2) ||
      (a%3==2 && posible P m k ((2*a-1)/3)) ||
      (a%4==1 && posible P m k ((3*a+1)/4)))

theorem admite (u : 0<a) (w : Ruta a s) (l : m≤s) (t : P s=true) :
    posible P m d a=true := by
  induction d generalizing a with
  | zero =>
    have := RelojFuente.limite u w
    simp [posible,show m≤a by omega]
  | succ d ih =>
    have := RelojFuente.limite u w
    rw [posible,decide_eq_true (show m≤a by omega),Bool.true_and]
    obtain ⟨k,h⟩ := w
    cases h with
    | fin => simp [t]
    | @paso a b _ _ q h =>
      have e := ih (menor u q).1 ⟨_,h⟩
      rcases q with ⟨_,f⟩|⟨_,f,r⟩|⟨f,r⟩|⟨_,_,f,_⟩
      · rw [f] at e
        simp [e]
      · rw [show b=(3*a+1)/4 by omega] at e
        simp [f,e]
      · rw [show b=(2*a-1)/3 by omega] at e
        simp [f,e]
      · rw [f] at e
        simp [e]

def solo (P : Nat → Bool) (m d L v : Nat) : Bool :=
  (List.range (2*L)).all fun w => w==v || !(posible P m d (origen w))

theorem aisla (p : solo P m d L v=true)
    (q : ∀ t, Hoja (origen v) t → m≤t ∧ P t=true)
    (h : Red L 0 x y) :
    (x=origen v ∨ (m≤x ∧ P x=true)) ↔ (y=origen v ∨ (m≤y ∧ P y=true)) := by
  induction h with
  | vuelta _ ih => exact ih.symm
  | unir _ _ i j => exact i.trans j
  | @hoja k x s u w f =>
    obtain ⟨i,b,h⟩ := f
    rw [show i=0 by omega] at h
    change Hoja x s at h
    have z := positivoLado w
    have e : ∃ r, r<2*L ∧ origen r=x := by
      rcases w with rfl|rfl
      · exact ⟨2*k,by omega,by unfold origen; split <;> omega⟩
      exact ⟨2*k+1,by omega,by unfold origen; split <;> omega⟩
    obtain ⟨r,l,g⟩ := e
    constructor
    · rintro (a|a)
      · exact .inr (q _ (a ▸ h))
      have : r=v := by
        have o := List.all_eq_true.mp p r (List.mem_range.mpr l)
        rw [g] at o
        have t := admite (d:=d) z (mismo _) a.1 a.2
        simpa [t] using o
      exact .inr (q _ (by rwa [← this,g]))
    rintro (a|a)
    · have c := (clase (cota z (Classical.choose_spec h.1)).1).mp h.2
      clear p q h w g
      rcases c with c|⟨c,_⟩ <;> unfold origen at a
      all_goals split at a <;> omega
    have o := List.all_eq_true.mp p r (List.mem_range.mpr l)
    rw [g] at o
    have t := admite (d:=d) z h.1 a.1 a.2
    have j : r=v := by simpa [t] using o
    exact .inl (by rw [← j,g])


theorem certificado (y : v<2*L) (p : solo P m d L v=true)
    (q : ∀ t, Hoja (origen v) t → m≤t ∧ P t=true) : ¬Menor v L 0 := by
  rintro ⟨w,l,_,h⟩
  have o := List.all_eq_true.mp p w (List.mem_range.mpr (show w<2*L by omega))
  have a : 0<origen w := by unfold origen; split <;> omega
  rcases (aisla p q h).mp (.inl rfl) with u|u
  · obtain ⟨s,j⟩ := hay a
    have i := q _ (u ▸ j)
    have t := admite (d:=d) a j.1 i.1 i.2
    simp [t,show w≠v by omega] at o
  have t := admite (d:=d) a (mismo _) u.1 u.2
  simp [t,show w≠v by omega] at o

end PisoMinimo

#print axioms PisoMinimo.certificado
