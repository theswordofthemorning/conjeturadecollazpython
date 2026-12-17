/- Cotas en el origen para cualquier código sin conexión a elegido
   menor en el corte. Dos hojas a la izquierda y tres a la derecha. -/
import PrimeraRama
namespace PisoMinimo
open Salidas VecinasPrefijo TerminalesHuella InduccionImpares
variable {v a b c L H : Nat}

def Dos (a : Nat) := ∃ s t, ∀ y, Hoja a y → y=s ∨ y=t
def Tres (a : Nat) := ∃ s t w, ∀ y, Hoja a y → y=s ∨ y=t ∨ y=w

theorem incluye (q : Sencilla a) : Dos a := by
  obtain ⟨s,p⟩ := q
  exact ⟨s,s,fun _ h => .inl (p _ h)⟩

theorem segunda (p : Corte a c b) (q : Sencilla b) : Dos a := by
  obtain ⟨s,u⟩ := p.rama.2.2.2
  obtain ⟨t,w⟩ := q
  exact ⟨s,t,fun _ h => (u _ (p.todas _ h)).imp_right (w _)⟩

theorem tercera (p : Corte a c b) (q : Dos b) : Tres a := by
  obtain ⟨s,u⟩ := p.rama.2.2.2
  obtain ⟨t,w,z⟩ := q
  exact ⟨s,t,w,fun _ h => (u _ (p.todas _ h)).imp_right (z _)⟩

theorem umbral (u : 0<v) (g : 0<a) (r : Respeta v a)
    (p : Corte a c b) (s : ¬Sencilla b) :
    16*v≤c ∨ 128*v+25≤9*c ∨ 12*v+5≤c ∧ c%9=8 := by
  have f := (cota g (Classical.choose_spec p.camino)).1
  obtain ⟨h,_,w⟩ := menor f p.paso
  have rb := hereda (hereda r p.camino) (uno p.paso)
  obtain ⟨d,e,q⟩ := primera u rb h s
  have x := (altura rb h q).1
  have y := p.rama.2.1
  have m := q.mitad (by omega)
  rcases (altura r g p).2 with l|l|l
  · exact .inl (by omega)
  · have := q.impar y l
    exact .inr (.inl (by omega))
  exact .inr (.inr l)

theorem doce (u : 0<v) (g : 0<a) (r : Respeta v a) (s : ¬Dos a) :
    ∃ c, 12*v+1≤c ∧ (c=a ∨ 4*c≤3*a+1) ∧
      (a%3≠2 → 2*c≤a) ∧ (a%3=1 → a%2=1 → 8*c≤3*a+1) := by
  obtain ⟨c,b,p⟩ := primera u r g (fun q => s (incluye q))
  have := umbral u g r p (fun q => s (segunda p q))
  exact ⟨c,by omega,p.largo,p.mitad,p.impar⟩

theorem izquierda (u : 0<v) (g : 0<a) (r : Respeta v a) (h : a≤12*v) : Dos a := by
  apply Classical.byContradiction
  intro s
  obtain ⟨c,l,t,_⟩ := doce u g r s
  omega

theorem derecha (u : 0<v) (g : 0<a) (r : Respeta v a) (h : 2*a≤81*v) (o : a%9≠8) :
    Tres a := by
  by_cases s : Sencilla a
  · obtain ⟨t,q⟩ := s
    exact ⟨t,t,t,fun _ w => .inl (q _ w)⟩
  obtain ⟨c,b,p⟩ := primera u r g s
  apply tercera p
  apply Classical.byContradiction
  intro m
  have f := (cota g (Classical.choose_spec p.camino)).1
  obtain ⟨l,_,w⟩ := menor f p.paso
  have rb := hereda (hereda r p.camino) (uno p.paso)
  obtain ⟨d,t,_,z,j⟩ := doce u l rb m
  have y := p.rama.2.1
  have := z (by omega)
  have := p.largo
  rcases (altura r g p).2 with q|q|q
  · omega
  · have := j y q
    omega
  omega

theorem inicial (u : 0<v) (h : v/2<L) (p : ¬Menor v L H) :
    (v%2=0 → Dos (origen v)) ∧ (v%2=1 → Tres (origen v)) := by
  have r : Respeta v (origen v) := inicio h p (Nat.zero_le _)
  have g : 0<origen v := by unfold origen; split <;> omega
  constructor
  · intro y
    exact izquierda u g r (by unfold origen; split <;> omega)
  intro y
  exact derecha u g r (by unfold origen; split <;> omega) (by unfold origen; split <;> omega)

end PisoMinimo
#print axioms PisoMinimo.umbral
#print axioms PisoMinimo.doce
#print axioms PisoMinimo.inicial
