import CodexBPrecioTecho

/- Codex B · Cualquier mejora fija produce una visita bajo un techo
   proporcional común. El primer encuentro bajo techo queda determinado. -/
namespace CodexBPrimeraAcotada
open Filter CodexBEntorno CodexBPrecioTecho CodexBPotencialCaja Salidas Reinicios
variable {x y z C i j q K b t u : ℕ}

theorem altura (h : 2^i≤C) (l : y≤x) : Dentro (C*x) i y := by
  intro k p
  exact (CodexBReservaCaja.cota y k).trans
    (Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) p).trans h) l)

theorem levanta (p : 0<z) (e : iterar i z=iterar j x) (v : Mejora x j z i)
    (s : z<t) (h : 2^(i+j)≤C) :
    Cita (x+2^j*3^peso i z*t) j (C*(x+2^j*3^peso i z*t)) := by
  let y := z+2^i*3^peso j x*t
  have m : y<x+2^j*3^peso i z*t := by
    unfold y
    rcases v with l|⟨l,u⟩
    · have q := Nat.mul_le_mul_right t l
      rw [Nat.succ_mul] at q
      omega
    · rw [l];omega
  refine ⟨altura ((Nat.pow_le_pow_right (by decide) (by omega : j≤i+j)).trans h) le_rfl,
    y,i,by unfold y;omega,m,?_,
    altura ((Nat.pow_le_pow_right (by decide) (by omega : i≤i+j)).trans h) m.le⟩
  unfold y
  rw [mul_assoc,mul_assoc,(alzar _ _ _).1,(alzar _ _ _).1,e,mul_left_comm (3^peso i z)]

theorem suficiente (r : Pierde x j) :
    ∃ A, 0<A ∧ ∀ C, A≤C → ∀ᶠ d in cerca, Cita (x+d) j (C*(x+d)) := by
  obtain ⟨z,i,p,e,v⟩ := r
  refine ⟨2^(i+j),by positivity,fun C h=>?_⟩
  have s := (dos j).prod (tres (peso i z))
  refine (s.divide.and ((cociente s).eventually (alto z))).mono ?_
  rintro d ⟨m,t⟩
  simpa only [Nat.mul_div_cancel' m] using levanta p e v t h

def Primero (x j : ℕ) := Pierde x j ∧ ∀ i<j, ¬Pierde x i
def PrimeroBajo (x j b : ℕ) := Cita x j b ∧ ∀ i<j, ¬Visita x i b

theorem exacta (p : 0<x) (r : Primero x j) :
    ∃ A, 0<A ∧ ∀ C, A≤C → ∀ᶠ d in cerca, PrimeroBajo (x+d) j (C*(x+d)) := by
  obtain ⟨A,l,h⟩ := suficiente r.1
  refine ⟨A,l,fun C q=>((h C q).and
    (finitos j (fun i _=>necesaria p i C))).mono ?_⟩
  exact fun _ g=>⟨g.1,fun i w v=>r.2 i w (g.2 i w v)⟩

theorem criterio (p : 0<x) (j : ℕ) :
    Pierde x j ↔ ∃ C, ∃ᶠ d in cerca, Visita (x+d) j (C*(x+d)) := by
  constructor
  · intro q
    obtain ⟨A,_,s⟩ := suficiente q
    exact ⟨A,((s A le_rfl).mono (fun _ r=>r.2)).frequently⟩
  · rintro ⟨C,h⟩
    obtain ⟨_,v,t⟩ := (h.and_eventually (necesaria p j C)).exists
    exact t v

theorem sin_visita (p : 0<x) (w : ¬Pierde x j) (C : ℕ) :
    ∀ᶠ d in cerca, ∀ i≤j, ¬Visita (x+d) i (C*(x+d)) := by
  exact (finitos (j+1) (fun i _=>necesaria p i C)).mono
    (fun _ h i l t=>w (prolonga (h i (by omega) t) l))

end CodexBPrimeraAcotada

#print axioms CodexBPrimeraAcotada.suficiente
#print axioms CodexBPrimeraAcotada.exacta
#print axioms CodexBPrimeraAcotada.criterio
#print axioms CodexBPrimeraAcotada.sin_visita
