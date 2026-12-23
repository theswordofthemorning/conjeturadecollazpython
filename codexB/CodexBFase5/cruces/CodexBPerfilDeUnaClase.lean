import CodexBNivelesDeIdentidad

/- Codex B · Perfil de una clase a radio R: qué mapas de R
   ocurren en ella, sin fijar el viajero central. La diferencia
   entre dos perfiles siempre se localiza en una lista finita.
   Todas las clases todavía fuera de la lista tienen el mismo
   perfil completo. La pertenencia a una clase sigue siendo global. -/
namespace CodexBPerfilDeUnaClase
open CodexBEncuentroDieciseis (viajero)
open CodexBRepresentantesFinitos
open CodexBOrdenDeLaBola (Compatible)
open CodexBRedEnUno (Igual radio)
open CodexBLeeElCentro (minimo)
open CodexBUnoOInfinitos (antes despues)
open CodexBDicotomiaDeLaBola (copia)
open IgualdadIdentitaria
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y a b R : ℕ}
set_option maxHeartbeats 1250000

def Aparece (R x a : ℕ) := ∃ b, viajero b ∧ Igual R a b ∧ Identicos x b
def Mismos (R x y : ℕ) := ∀ a, viajero a → (Aparece R x a ↔ Aparece R y a)
def Separa (R : ℕ) := ∀ x, 0<x → ∀ y, 0<y → Mismos R x y → Identicos x y

theorem refleja (R a : ℕ) : Igual R a a :=
  CodexBBolaDeLaCarta.bola (D:=radio R) (x:=a) rfl le_rfl

theorem contiene (p : viajero a) (g : Identicos x a) : Aparece R x a :=
  ⟨a,p,refleja _ _,g⟩

theorem lectura (h : 0<x) (p : viajero a) :
    Aparece R x a ↔ R<minimo a ∨ Identicos x a := by
  constructor
  · rintro ⟨b,l,e,t⟩
    rcases lt_or_ge R (minimo a) with u|u
    · exact .inl u
    exact .inr (((despues p).mp u b l e) ▸ t)
  rintro (u|u)
  · obtain ⟨b,_,_,t,f,g⟩ := copia p ((antes p).mp u) h 0
    exact ⟨b,t,f,identicos_symm g⟩
  exact contiene p u

theorem lista (p : Lista R a) : Aparece R x a ↔ Identicos x a := by
  constructor
  · rintro ⟨b,l,f,g⟩
    exact ((despues p.1).mp p.2 b l f) ▸ g
  exact contiene p.1

theorem soporte (p : 0<x) (q : 0<y) :
    Mismos R x y ↔ ∀ a, Lista R a → (Identicos x a ↔ Identicos y a) := by
  constructor
  · intro t a h
    exact (lista h).symm.trans ((t a h.1).trans (lista h))
  intro t a h
  rw [lectura p h,lectura q h]
  rcases lt_or_ge R (minimo a) with v|v
  · exact iff_of_true (.inl v) (.inl v)
  exact or_congr Iff.rfl (t a ⟨h,v⟩)

theorem igual (g : Identicos x y) : Mismos R x y := by
  intro a _
  exact ⟨fun ⟨b,l,f,t⟩=>⟨b,l,f,identicos_trans (identicos_symm g) t⟩,
    fun ⟨b,l,f,t⟩=>⟨b,l,f,identicos_trans g t⟩⟩

theorem exacta (p : 0<x) (q : 0<y) :
    Mismos R x y ↔ Identicos x y ∨ (R<primero x ∧ R<primero y) := by
  constructor
  · intro h
    have t := (soporte p q).mp h
    rcases le_or_gt (primero x) R with f|f
    · obtain ⟨a,u,e⟩ := (minimo_clase p).mp f
      exact .inl (identicos_trans e (identicos_symm ((t a u).mp e)))
    rcases le_or_gt (primero y) R with g|g
    · obtain ⟨a,u,e⟩ := (minimo_clase q).mp g
      exact .inl (identicos_trans ((t a u).mpr e) (identicos_symm e))
    exact .inr ⟨f,g⟩
  rintro (g|⟨f,g⟩)
  · exact igual g
  exact (soporte p q).mpr fun a h=>iff_of_false
    (fun l=>f.not_ge ((minimo_clase p).mpr ⟨a,h,l⟩))
    (fun l=>g.not_ge ((minimo_clase q).mpr ⟨a,h,l⟩))

theorem primera (p : 0<x) (q : 0<y) (g : ¬Identicos x y) :
    ¬Mismos R x y ↔ min (primero x) (primero y)≤R := by
  rw [exacta p q,or_iff_right g,←lt_min_iff,not_lt]

theorem finito : Finitas ↔ ∃ R, Separa R := by
  rw [finitud]
  constructor
  · rintro ⟨R,h⟩
    refine ⟨R,fun x p y q t=>?_⟩
    rcases (exacta p q).mp t with g|g
    · exact g
    exact (g.1.not_ge ((minimo_clase p).mpr (h x p))).elim
  rintro ⟨R,h⟩
  by_cases c : Cubre R
  · exact ⟨R,c⟩
  unfold Cubre at c
  push Not at c
  obtain ⟨x,p,e⟩ := c
  have t : R<primero x := lt_of_not_ge (fun l=>e ((minimo_clase p).mp l))
  refine ⟨max R (primero x),fun y q=>?_⟩
  apply (minimo_clase q).mp
  rcases le_or_gt (primero y) R with u|u
  · exact u.trans (le_max_left _ _)
  rw [invariante q p (h _ q _ p ((exacta q p).mpr (.inr ⟨u,t⟩)))]
  exact le_max_right _ _

end CodexBPerfilDeUnaClase
#print axioms CodexBPerfilDeUnaClase.lectura
#print axioms CodexBPerfilDeUnaClase.soporte
#print axioms CodexBPerfilDeUnaClase.exacta
#print axioms CodexBPerfilDeUnaClase.primera
#print axioms CodexBPerfilDeUnaClase.finito
