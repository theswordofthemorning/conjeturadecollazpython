/- La primera separación deja un hijo de clase uno módulo tres.
   Para volver a separar se requiere al menos una división por dos. -/
import RamasMinimo
namespace PisoMinimo
open Salidas VecinasPrefijo TerminalesHuella
variable {v a b c d : Nat}

structure Corte (a c b : Nat) : Prop where
  camino : Ruta a c
  todas : Todas a c
  paso : Baja c b
  rama : Rama c b
  largo : c=a ∨ 4*c≤3*a+1
  mitad : a%3≠2 → 2*c≤a
  impar : a%3=1 → a%2=1 → 8*c≤3*a+1

theorem prolonga (g : 0<a) (w : Baja a d) (y : Todas a d)
    (p : Corte d c b) : Corte a c b := by
  have z := (menor g w).2.2
  have h := p.largo
  have m := p.mitad
  have q := p.rama.1
  have u : c≤d := by
    have := (menor g w).1
    omega
  refine ⟨unir (uno w) p.camino,fun _ e => p.todas _ (y _ e),p.paso,p.rama,
    .inr (by omega),?_,?_⟩
  · intro f
    rcases w with w|w|w|w
    · omega
    · have := m (by omega)
      omega
    · omega
    omega
  intro f o
  rcases w with w|w|w|w
  · omega
  · have := m (by omega)
    omega
  · omega
  have := m (by omega)
  omega

theorem primera (u : 0<v) (r : Respeta v a) (g : 0<a) (s : ¬Sencilla a) :
    ∃ c b, Corte a c b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases bajar u r g with h|⟨d,w,y|y⟩
    · exact False.elim (s h)
    · have z : ¬Sencilla d := by
        rintro ⟨t,q⟩
        exact s ⟨t,fun _ h => q _ (y _ h)⟩
      obtain ⟨f,l,_⟩ := menor g w
      obtain ⟨c,b,p⟩ := ih d l (hereda r (uno w)) f z
      exact ⟨c,b,prolonga g w y p⟩
    have := y.1
    exact ⟨a,d,mismo _,fun _ h => h,w,y,.inl rfl,by omega,by omega⟩

theorem altura (r : Respeta v a) (g : 0<a) (p : Corte a c b) :
    4*v+1≤c ∧ (2*b=c ∨ b%2=1 ∨ (12*v+5≤c ∧ c%9=8)) := by
  have rc := hereda r p.camino
  have f := (cota g (Classical.choose_spec p.camino)).1
  obtain ⟨h,_,w⟩ := menor f p.paso
  have rb := hereda rc (uno p.paso)
  have y := unoTres h rb p.rama.2.1
  refine ⟨by omega,?_⟩
  rcases p.rama.2.2.1 with q|q|⟨n,e,t⟩
  · exact .inl q
  · exact .inr (.inl q)
  have x : Baja b (27*n+20) := .inl ⟨by omega,by omega⟩
  have z : Baja (27*n+20) (18*n+13) := .inr (.inr (.inl ⟨by omega,by omega⟩))
  have l := unoTres (by omega : 0<18*n+13) (hereda rb (unir (uno x) (uno z))) (by omega)
  exact .inr (.inr ⟨by omega,by omega⟩)

end PisoMinimo
#print axioms PisoMinimo.primera
#print axioms PisoMinimo.altura
