/- Incorporar las dos fechas del borde al criterio de apoyo sin
   ampliar la huella de los otros índices. -/
import CincoEnlace
namespace InduccionEnlace
open Salidas Copa RaicesGrafo HuellaPrefijo PuertosHuella InduccionAisladas
open InduccionVecinas InyeccionRaices FalloMenor

def Rapida (k H a : Nat) := Apoyada k H a ∨
    (∃ r, iterar H a=16*r+11 ∧ Puerto k (27*r+20)) ∨
    ∃ b, CincoEnlace.Forma (iterar H a) b ∧ Puerto k b

def Cubierta (k H : Nat) :=
    (Rapida k H (9*k+2) ∧ Rapida k H (81*k+20)) ∨
    (Cruce H (9*k+2) (81*k+20) ∧ (Rapida k H (9*k+2) ∨ Rapida k H (81*k+20)))

def Pendiente (k H : Nat) := ¬Cubierta k H → ∀ a, Lado k a →
    ¬Rapida k H a → ∃ i, H+6≤i ∧ Puerto k (iterar i a)

theorem exacta {k H a : Nat} : Rapida k H a ↔
    Apoyada k H a ∨ ∃ i, i≤H+5 ∧ Puerto k (iterar i a) := by
  unfold Rapida
  by_cases n : Apoyada k H a
  · exact iff_of_true (Or.inl n) (Or.inl n)
  rw [or_iff_right n,or_iff_right n,← CincoEnlace.cuarta n,← CincoEnlace.quinta n]
  constructor
  · rintro (v|v)
    · exact ⟨_,by omega,v⟩
    exact ⟨_,by omega,v⟩
  rintro ⟨i,l,v⟩
  have := (CuatroEnlace.borde n v).1
  rcases (show i=H+4 ∨ i=H+5 by omega) with rfl|rfl
  · exact Or.inl v
  exact Or.inr v

theorem paso {k H : Nat} (h : ∀ m, m<k → Ambos m) (p : Pendiente k H) : Ambos k := by
  have usarInicio (a i : Nat) (u : Puerto k (iterar i a)) : Llega a := by
    obtain ⟨m,l,v⟩ := equivale.mp u
    apply (mismo_fin (show Junta a (iterar i a) from ⟨i,0,rfl⟩)).mpr
    rcases v with v|v
    · rw [v]; exact (h m l).1
    rw [v]; exact (h m l).2
  have f {a : Nat} (v : Rapida k H a) : Llega a := by
    rcases exacta.mp v with t|⟨i,_,q⟩
    · exact usar h t
    exact usarInicio a i q
  by_cases b : Cubierta k H
  · rcases b with ⟨x,y⟩|⟨c,x|y⟩
    · exact ⟨f x,f y⟩
    · exact ambos (encuentro c) (Or.inl rfl) (f x)
    exact ambos (encuentro c) (Or.inr rfl) (f y)
  have t {a : Nat} (l : Lado k a) : Llega a := by
    by_cases v : Rapida k H a
    · exact f v
    obtain ⟨i,_,q⟩ := p b a l v
    exact usarInicio a i q
  exact ⟨t (Or.inl rfl),t (Or.inr rfl)⟩

theorem reduccion (H : Nat → Nat) : UnaClase.Todas ↔ ∀ k, 0<k → Pendiente k (H k) := by
  constructor
  · intro t k g _ a l n
    obtain ⟨i,e⟩ := t a (by unfold Lado at l; omega)
    have u : Puerto k (iterar (i+1) a) := by
      rw [sumar,e,show iterar 1 1=2 by decide]
      exact equivale.mpr ⟨0,g,Or.inl rfl⟩
    have w : ¬i+1≤H k+5 := fun p => n (exacta.mpr (Or.inr ⟨_,p,u⟩))
    exact ⟨i+1,by omega,u⟩
  intro r
  have total (k : Nat) : Ambos k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases e : k=0
      · subst k; exact ⟨⟨1,by decide⟩,⟨6,by decide⟩⟩
      exact paso ih (r k (by omega))
  exact (cierre completa).mpr (fun k => Or.inl (juntar (total k)))

#print axioms exacta
#print axioms paso
#print axioms reduccion
end InduccionEnlace
