/- Ordenar cada par de costes conserva la distribución. Si el mínimo con
   respuesta al exterior coincide con el de asignación previa, el resultado
   del ordenamiento representa el coste de la reserva en cada máscara. -/
import Init
namespace Franjas.OrdenReserva
abbrev Palabra := List Bool
abbrev Coste := Palabra → Nat

def mezcla : Palabra → Palabra → Palabra → Palabra
  | [], _, _ => []
  | b::r, u, x => (if b then u.headD false else x.headD false) :: mezcla r u.tail x.tail

def baja (f : Coste) : Coste := fun x => min (f (false::x)) (f (true::x))
def alta (f : Coste) : Coste := fun x => max (f (false::x)) (f (true::x))

def orden (f : Coste) : Coste
  | [] => f []
  | true::r => orden (baja f) r
  | false::r => orden (alta f) r

def fija (f : Coste) (r : Palabra) (d : Nat) :=
  ∃ u, ∀ x, f (mezcla r u x) ≤ d

def responde (f : Coste) (r : Palabra) (d : Nat) :=
  ∀ x, ∃ u, f (mezcla r u x) ≤ d

theorem superior {f : Coste} {r : Palabra} {d : Nat} (p : fija f r d) :
    orden f r ≤ d := by
  obtain ⟨u,h⟩ := p
  induction r generalizing f u with
  | nil => exact h []
  | cons b r ih =>
    cases b
    · apply ih (f:=alta f) (u:=u.tail)
      intro x
      have a := h (false::x)
      have c := h (true::x)
      simp [mezcla,alta] at a c ⊢
      omega
    · apply ih (f:=baja f) (u:=u.tail)
      intro x
      have a := h (false::x)
      simp [mezcla] at a
      unfold baja
      cases e : (u.head?).getD false <;> rw [e] at a <;> omega

theorem inferior {f : Coste} {r : Palabra} {d : Nat} (p : orden f r ≤ d) :
    responde f r d := by
  intro x
  induction r generalizing f x with
  | nil => exact ⟨[],p⟩
  | cons b r ih =>
    cases b
    · obtain ⟨u,h⟩ := ih (f:=alta f) p x.tail
      refine ⟨false::u, ?_⟩
      simp [mezcla]
      unfold alta at h
      cases (x.head?).getD false <;> omega
    · obtain ⟨u,h⟩ := ih (f:=baja f) p x.tail
      unfold baja at h
      by_cases a : f (false::mezcla r u x.tail) ≤ d
      · exact ⟨false::u, by simpa [mezcla] using a⟩
      exact ⟨true::u, by simp [mezcla]; omega⟩

theorem identifica (f : Coste) (r : Palabra) (d : Nat) (h : responde f r d → fija f r d) :
    orden f r ≤ d ↔ fija f r d :=
  ⟨fun p => h (inferior p), superior⟩

def cuenta (d : Nat) : Nat → Coste → Nat
  | 0, f => if f [] ≤ d then 1 else 0
  | n+1, f => cuenta d n (fun x => f (false::x)) + cuenta d n (fun x => f (true::x))

theorem pareja (n d : Nat) (f g : Coste) :
    cuenta d n (fun x => min (f x) (g x)) + cuenta d n (fun x => max (f x) (g x)) =
    cuenta d n f + cuenta d n g := by
  induction n generalizing f g with
  | zero =>
    simp only [cuenta]
    split <;> split <;> split <;> split <;> omega
  | succ n ih =>
    have a := ih (fun x => f (false::x)) (fun x => g (false::x))
    have b := ih (fun x => f (true::x)) (fun x => g (true::x))
    simp only [cuenta]
    omega

theorem distribucion (n d : Nat) (f : Coste) : cuenta d n (orden f) = cuenta d n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change cuenta d n (orden (alta f)) + cuenta d n (orden (baja f)) = _
    rw [ih,ih,Nat.add_comm]
    exact pareja n d (fun x => f (false::x)) (fun x => f (true::x))

#print axioms identifica
#print axioms distribucion
end Franjas.OrdenReserva
