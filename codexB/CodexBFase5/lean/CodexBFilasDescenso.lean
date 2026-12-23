import CodexBFilasEnteras

/- Codex B · Filas completas con caída tan fuerte como se pida.
   El mismo x queda fijado a la misma fecha. Las copias conservan
   el descenso y los dos relojes, pero su destino varía. -/
namespace CodexBFilasDescenso
open Salidas Reinicios CodexBFilasEnteras CodexBTrazo CodexBTamanoSocio
open CodexBIdentidad IgualdadIdentitaria CodexBSincronia
variable {x y d w r t m b L B : ℕ}

def Cae (d w b x y : ℕ) := Trazo d w x y ∧ 2^b*y<x

theorem cae (v : 0<y) (g : Trazo d w x y) (l : 2*w+b<d) : Cae d w b x y := by
  have a := amplifica g (b:=b+1) (by omega)
  have f : 0<2^b*y := by positivity
  rw [pow_succ',mul_assoc] at a
  exact ⟨g,by omega⟩

theorem traslada (g : Filas m L t d w y) (l : 2*w+b<d) (v : 0<y) (k : ℕ) :
    ∀ i≤L, ∀ r<m, Cae d w b (r+m*(t+i+2^d*k)) (y+3^w*(m*k)) := by
  intro i a r j
  obtain ⟨h,u⟩ := g i a r j
  rw [show r+m*(t+i+2^d*k)=r+m*(t+i)+2^d*(m*k) by ring]
  apply cae (by positivity) _ l
  have q := alzar d (r+m*(t+i)) (m*k)
  rwa [h,u] at q

theorem fase (p : 0<x) (u : 0<m) (L B b : ℕ) :
    ∃ W, ∀ w≥W, ∃ H, ∀ d≥H, ∃ t>B, 2*w+b<d ∧ Filas m L t d w (iterar d x) := by
  obtain ⟨W,f⟩ := todas u L
  refine ⟨W,fun w a=>?_⟩
  obtain ⟨H,g⟩ := f w a
  refine ⟨H+x+2*w+b+1+m*B,fun d l=>?_⟩
  have q : iterar d x%3≠0 := by
    intro h
    have := Nat.le_of_dvd p ((CodexBFaseTrece.tres _ _).mp h)
    have := Nat.lt_two_pow_self (n:=d)
    omega
  have h : m*B<2^(d-2*w)*iterar d x := by
    have := Nat.lt_two_pow_self (n:=d-2*w)
    exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (BasesPadres.positivo _ _ p))
  obtain ⟨t,e,r⟩ := g d (by omega) _ q B h
  exact ⟨t,e,by omega,r⟩

theorem padres (p : 0<x) (L B b : ℕ) :
    ∃ d w t, B<t ∧ ∀ k, ∀ i≤L, ∀ r<589824,
      Cae d w b (r+589824*(t+i+2^d*k)) (iterar d x+3^w*(589824*k)) := by
  obtain ⟨W,f⟩ := fase p (by decide : 0<589824) L B b
  obtain ⟨H,g⟩ := f W le_rfl
  obtain ⟨t,e,l,u⟩ := g H le_rfl
  exact ⟨H,W,t,e,traslada u l (BasesPadres.positivo _ _ p)⟩

theorem origen (g : Filas m L t d w (iterar d x))
    {i : ℕ} (l : i≤L) (a : r<m) : Identicos x (r+m*(t+i)) :=
  (shortcut _ _).mpr ⟨d,d,(g _ l _ a).1.symm⟩

theorem dentro (p : 0<x) (u : 0<m) (L B b : ℕ) :
    ∃ d w t, B<t ∧ ∀ k, ∀ i≤L, ∀ r<m,
      Cae d w b (r+m*(t+i+2^d*k)) (iterar d x+3^w*(m*k)) ∧
      Cae d w b (r+m*(t+i+1+2^d*k)) (iterar d x+3^w*(m*k)) := by
  obtain ⟨W,f⟩ := fase p u (L+1) B b
  obtain ⟨H,g⟩ := f W le_rfl
  obtain ⟨t,e,l,s⟩ := g H le_rfl
  have q := traslada s l (BasesPadres.positivo _ _ p)
  refine ⟨H,W,t,e,fun k i j r a=>⟨q k _ (by omega) _ a,?_⟩⟩
  rw [add_assoc t i 1]
  exact q k _ (by omega) _ a

end CodexBFilasDescenso

#print axioms CodexBFilasDescenso.traslada
#print axioms CodexBFilasDescenso.fase
#print axioms CodexBFilasDescenso.padres
#print axioms CodexBFilasDescenso.dentro

