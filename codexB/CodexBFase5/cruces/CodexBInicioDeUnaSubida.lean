import CodexBDosSustituciones

/- Codex B · R200. La flecha ascendente se puede leer en
   ambos sentidos. Basta un resto binario para salir y un
   resto ternario para saber si se puede retroceder. -/
namespace CodexBInicioDeUnaSubida
open CodexBDosSustituciones (Regla Bueno Sube punto indice origen exacta sitio_d)
open CodexBTodasLasUniones (Sitio)
open CodexBTechoHastaD (EsD Vuelve)
open CodexBOchoFilas (U)
open IgualdadIdentitaria (Identicos identicos_trans identicos_refl identicos_symm)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {r s t u v : ℕ}
set_option maxHeartbeats 1900000

def Sale (r : ℕ) :=
  (r%2=0 ∧ r%8≠6) ∨ (r%8=7 ∧ r%32≠15)
def Entra (s : ℕ) := s%3=0 ∨ s%9=8
def Pie (r : ℕ) := Bueno r ∧ ¬Entra r
def Candidato (r : ℕ) := 0<r ∧ Sale r ∧ ¬Entra r

theorem crece (a : 0<r) (h : Regla r s) : r<s := by
  rcases h with ⟨_,e,g⟩|⟨_,e,g⟩ <;> omega

theorem dominio (a : 0<r) (h : Regla r s) : Bueno r := by
  refine ⟨a,?_⟩
  rcases h with ⟨_,e,g⟩|⟨_,e,g⟩ <;> omega

theorem imagen (h : Regla r s) : Entra s := by
  unfold Entra
  rcases h with ⟨_,e,g⟩|⟨_,e,g⟩ <;> omega

theorem funcional (h : Regla r s) (g : Regla r t) : s=t := by
  rcases h with ⟨_,e,a⟩|⟨_,e,a⟩ <;> rcases g with ⟨_,f,b⟩|⟨_,f,b⟩ <;> omega

theorem inyectiva (h : Regla r t) (g : Regla s t) : r=s := by
  rcases h with ⟨_,e,a⟩|⟨_,e,a⟩ <;> rcases g with ⟨_,f,b⟩|⟨_,f,b⟩ <;> omega

theorem siguiente (p : Bueno r) : Sale r ↔ ∃ s, Bueno s ∧ Sube r s := by
  unfold Sale
  constructor
  · rintro (⟨u,h⟩|⟨u,h⟩)
    · have a : Bueno (3*(r/2)) := by unfold Bueno at *;omega
      exact ⟨_,a,(exacta p a).mpr (.inl ⟨r/2,by omega,rfl⟩)⟩
    have a : Bueno (9*(r/8)+8) := by unfold Bueno at *;omega
    exact ⟨_,a,(exacta p a).mpr (.inr ⟨r/8,by omega,rfl⟩)⟩
  rintro ⟨s,q,g⟩
  have e := (exacta p q).mp g
  unfold Bueno at q
  rcases e with ⟨_,f,b⟩|⟨_,f,b⟩ <;> omega

theorem anterior (q : Bueno s) : Entra s ↔ ∃ r, Bueno r ∧ Sube r s := by
  constructor
  · rintro (u|u)
    · have a : Bueno (2*(s/3)) := by unfold Bueno at *;omega
      exact ⟨_,a,(exacta a q).mpr (.inl ⟨s/3,rfl,by omega⟩)⟩
    have a : Bueno (8*(s/9)+7) := by unfold Bueno at *;omega
    exact ⟨_,a,(exacta a q).mpr (.inr ⟨s/9,rfl,by omega⟩)⟩
  rintro ⟨r,p,g⟩
  exact imagen ((exacta p q).mp g)

theorem identifica (g : Sube r s) : Identicos (punto r) (punto s) := by
  obtain ⟨_,d,_,h⟩ := g
  rw [←h]
  exact CodexBCincoPosiciones.mismo _ d

inductive Cadena : ℕ → ℕ → Prop
  | uno {r : ℕ} (h : Bueno r) : Cadena r r
  | mas {r s t : ℕ} (a : Cadena r s) (h : Regla s t) (q : Bueno t) : Cadena r t

theorem extremos (h : Cadena r s) : Bueno r ∧ Bueno s ∧ r≤s ∧ Identicos (punto r) (punto s) := by
  induction h with
  | uno p => exact ⟨p,p,le_rfl,identicos_refl _⟩
  | mas _ g q ih =>
    exact ⟨ih.1,q,ih.2.2.1.trans (crece ih.2.1.1 g).le,identicos_trans ih.2.2.2
      (identifica ((exacta ih.2.1 q).mpr g))⟩

theorem unico (h : Cadena r t) (p : Pie r) (j : Cadena s t) (q : Pie s) : r=s := by
  induction h generalizing s with
  | uno _ =>
    cases j with
    | uno _ => rfl
    | mas _ e _ => exact False.elim (p.2 (imagen e))
  | mas _ e _ ih =>
    cases j with
    | uno _ => exact False.elim (q.2 (imagen e))
    | mas g f _ =>
      obtain rfl := inyectiva e f
      exact ih g q

theorem inicio (q : Bueno s) : ∃! r, Pie r ∧ Cadena r s := by
  have t : ∃ r, Pie r ∧ Cadena r s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      by_cases e : Entra s
      · obtain ⟨u,p,f⟩ := (anterior q).mp e
        obtain ⟨r,a,b⟩ := ih _ f.1 p
        exact ⟨r,a,.mas b ((exacta p q).mp f) q⟩
      exact ⟨s,⟨q,e⟩,.uno q⟩
  obtain ⟨r,a,b⟩ := t
  exact ⟨r,⟨a,b⟩,fun _ h=>unico h.2 h.1 b a⟩

end CodexBInicioDeUnaSubida
#print axioms CodexBInicioDeUnaSubida.funcional
#print axioms CodexBInicioDeUnaSubida.inyectiva
#print axioms CodexBInicioDeUnaSubida.siguiente
#print axioms CodexBInicioDeUnaSubida.anterior
#print axioms CodexBInicioDeUnaSubida.extremos
#print axioms CodexBInicioDeUnaSubida.inicio
