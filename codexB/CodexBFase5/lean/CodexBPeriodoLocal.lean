import CodexBEntornoCiclo
import CodexBLeyVuelta

/- Codex B · La vuelta se estabiliza en cada entorno perforado
   de un centro que desemboca en cualquier ciclo positivo de T. -/
namespace CodexBPeriodoLocal
open Filter CodexBEntorno CodexBFila CodexBEntrada CodexBRecorrido
open CodexBProgresionCopia CodexBVueltasAfines CodexBLeyVuelta
variable {x y i j k K H : ℕ}

theorem entero (g : Vuelve x) : ∃ j, Periodo x j := by
  have r : ∃ d, 0<d ∧ L^[d] x=x := by
    obtain ⟨d,e⟩ := g
    exact ⟨_,by omega,e⟩
  exact ⟨Nat.find r,(Nat.find_spec r).1,(Nat.find_spec r).2,
    fun _ p l h=>Nat.find_min r l ⟨p,h⟩⟩

theorem unico (g : Periodo x i) (w : Periodo x j) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (w.2.2 _ g.1 l g.2.1).elim
  · exact l
  exact (g.2.2 _ w.1 l w.2.1).elim

theorem suave (K H : ℕ) : Suave (Modulo K H) := (dos (K+1)).prod (tres H)

theorem bases {M : ℕ} {P : ℕ → Prop} (m : Suave M) (h : ∀ᶠ d in cerca, P d) :
    ∃ k, M∣6^k ∧ P (6^k) := by
  obtain ⟨k,w⟩ := entorno.mp (m.divide.and h)
  exact ⟨k,w _ (by positivity) (dvd_refl _)⟩

theorem extiende {M : ℕ} {P : ℕ → Prop} (m : M∣6^k)
    (h : ∀ t, P (x+6^k+M*t)) : ∀ᶠ d in cerca, P (x+d) := by
  refine entorno.mpr ⟨k,?_⟩
  rintro _ v ⟨q,rfl⟩
  obtain ⟨a,w⟩ := m
  cases q with
  | zero => simp at v
  | succ q =>
    have e := h (a*q)
    rwa [←mul_assoc,←w,add_assoc,add_comm (6^k),←Nat.mul_succ] at e

theorem misma (p : Admite x) (r : Repite x) :
    ∃ k K H, Modelo K H (x+6^k) ∧ Modulo K H∣6^k ∧
      ∀ᶠ d in cerca, Replica (x+6^k) (x+d) := by
  obtain ⟨K,H,w⟩ := CodexBEntornoCiclo.modelo p r
  obtain ⟨k,m,h⟩ := bases (suave K H) w
  exact ⟨k,K,H,h,m,extiende m (copia h)⟩

theorem exacto_local (p : Admite x) (r : Repite x) :
    ∃ k j, 0<j ∧ ∀ᶠ d in cerca, Periodo (x+d) j ∧ forma (x+d)=forma (x+6^k) := by
  obtain ⟨k,_,_,m,_,h⟩ := misma p r
  obtain ⟨j,g⟩ := entero (afines m).1
  exact ⟨k,j,g.1,h.mono (fun _ w=>⟨(exacto m.1 w _).mp g,(comun m.1 w).symm⟩)⟩

end CodexBPeriodoLocal

#print axioms CodexBPeriodoLocal.entero
#print axioms CodexBPeriodoLocal.misma
#print axioms CodexBPeriodoLocal.exacto_local
