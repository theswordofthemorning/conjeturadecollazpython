import CodexBTestUves
import CodexBCostoConjunto

/- Codex B · Retirar un tramo común en una lista finita de rutas.
   La condición equivale a permitir un solo predecesor elegido
   en cada sitio. Solo importan las aristas usadas hasta el plazo. -/
namespace CodexBCancelarV
open Salidas CodexBEntrada CodexBIdentidad CodexBVertice IgualdadIdentitaria
open Finset
variable {x y z i j d k a b : ℕ} {s t : Finset ℕ}

def Usa (d : ℕ) (s : Finset ℕ) (z : ℕ) :=
  ∃ x∈s, ∃ i<d, iterar i x=z

def Cancela (d : ℕ) (s : Finset ℕ) :=
  ∀ x∈s, ∀ y∈s, ∀ i j, i+j≤d → iterar i x=iterar (i+j) y → x=iterar j y

def SinV (d : ℕ) (s : Finset ℕ) :=
  ∀ v, EsV v → ¬(Usa d s v ∧ Usa d s (impar v))

def Total (s : Finset ℕ) := ∀ d, Cancela d s

theorem reduce (p : Cancela d s) (q : t⊆s) (l : k≤d) : Cancela k t :=
  fun _ r _ u _ _ h=>p _ (q r) _ (q u) _ _ (h.trans l)

theorem mismo (p : Cancela d s) (l : i≤d) (h : x∈s) (g : y∈s)
    (e : iterar i x=iterar i y) : x=y := p _ h _ g i 0 l e

theorem ultima (d : ℕ) (s : Finset ℕ) : Cancela d s ↔
    ∀ x∈s, ∀ y∈s, ∀ i j, i+j=d → iterar i x=iterar d y → x=iterar j y := by
  constructor
  · rintro u x h y g i j rfl e
    exact u _ h _ g _ _ le_rfl e
  intro u x h y g i j l e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  exact u _ h _ g (i+k) j (by omega) (by rw [sumar,e,←sumar])

theorem usados (p : Cancela d s) (h : x∈s) (g : y∈s) (l : i≤j) (r : j<d)
    (e : T (iterar i x)=T (iterar j y)) : iterar i x=iterar j y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have f : iterar (i+1) x=iterar (i+1+k) y := by
    rw [show i+1+k=i+k+1 by omega,CodexBVisita.paso,CodexBVisita.paso,e]
  rw [p x h y g _ _ (by omega) f,←sumar,add_comm k]

theorem local_iff (d : ℕ) (s : Finset ℕ) :
    Cancela d s ↔ Set.InjOn T {z | Usa d s z} := by
  constructor
  · rintro p _ ⟨x,h,i,t,rfl⟩ _ ⟨y,g,j,r,rfl⟩ e
    rcases le_total i j with l|l
    · exact usados p h g l r e
    exact (usados p g h l t e.symm).symm
  intro f x h y g i j l e
  induction i with
  | zero => simpa [iterar] using e
  | succ i a =>
    apply a (by omega)
    apply f (show Usa d s (iterar i x) from ⟨x,h,i,by omega,rfl⟩)
      (show Usa d s (iterar (i+j) y) from ⟨y,g,i+j,by omega,rfl⟩)
    rwa [←CodexBVisita.paso,←CodexBVisita.paso,show i+j+1=i+1+j by omega]

theorem uves (d : ℕ) (s : Finset ℕ) : Cancela d s ↔ SinV d s := by
  rw [local_iff]
  constructor
  · rintro h v r ⟨p,q⟩
    unfold EsV at r
    have e : T v=T (impar v) := by unfold T impar;split_ifs <;> omega
    have t := h p q e
    unfold impar at t
    omega
  intro h x p y q e
  by_contra! t
  unfold T at e
  split_ifs at e
  · omega
  · exact h x (by unfold EsV;omega) ⟨p,by rwa [show impar x=y by unfold impar;omega]⟩
  · exact h y (by unfold EsV;omega) ⟨q,by rwa [show impar y=x by unfold impar;omega]⟩
  omega

end CodexBCancelarV

#print axioms CodexBCancelarV.ultima
#print axioms CodexBCancelarV.local_iff
#print axioms CodexBCancelarV.uves

