/- Reiniciar un prefijo en una visita o en el primer regreso.
   Los nuevos lados se representan por pares de hojas, sin renombrar
   los códigos de los extremos antiguos. -/
import PendienteInterior
namespace CambioAltura
open Salidas TerminalesHuella ComponenteTerminal RetornoElegido
open RedHuellas MaximoFibra PasoInterior InduccionImpares

variable {L H h x y z l j t i d s u : Nat} {P : Nat → Nat → Prop}

def Reinicio (H x d : Nat) :=
  d≤H ∨ ∃ l j, x=9*l+2 ∧ Primero l j d

theorem partir (p : Reinicio H x d) :
    Hojas (d+H) x s ↔ Hojas H x s ∨ Hojas H (iterar d x) s := by
  rw [EtiquetasRegreso.cola]
  constructor
  · rintro (⟨i,k,q⟩|q)
    · rcases p with b|⟨l,j,rfl,f⟩
      · exact Or.inl ⟨i,by omega,q⟩
      rw [f.2.1]
      exact (hasta f k q).imp (fun a => ⟨0,Nat.zero_le _,a⟩) (fun a => ⟨0,Nat.zero_le _,a⟩)
    exact Or.inr q
  rintro (⟨i,k,q⟩|q)
  · exact (EtiquetasRegreso.cola _ _ _ _).mp ⟨i,by omega,q⟩
  exact Or.inr q

theorem toca (a : Admite (2^(h+1)) x) (p : Reinicio H x d)
    (m : 13≤h) (k : 6*h/5≤H) :
    ∃ s, Hojas H x s ∧ Hojas H (iterar d x) s := by
  rcases p with b|⟨l,j,rfl,f⟩
  · obtain ⟨s,w⟩ := hay (positivo (admitePos a) d)
    exact ⟨s,⟨d,b,w⟩,0,Nat.zero_le _,w⟩
  rw [f.2.1]
  obtain ⟨s,b,w⟩ := comun a f m k
  exact ⟨s,b,0,Nat.zero_le _,w⟩

inductive Capa (L H : Nat) (P : Nat → Nat → Prop) : Nat → Nat → Prop where
  | base {x y : Nat} : Red L H x y → Capa L H P x y
  | par {x d s u : Nat} : Admite L x → P x d → Hojas H (iterar d x) s →
      Hojas H (iterar d x) u → Capa L H P s u
  | vuelta {x y : Nat} : Capa L H P x y → Capa L H P y x
  | unir {x y z : Nat} : Capa L H P x y → Capa L H P y z → Capa L H P x z

inductive Largo (L H : Nat) (P : Nat → Nat → Prop) : Nat → Nat → Prop where
  | base {x y : Nat} : Red L H x y → Largo L H P x y
  | mas {x d s : Nat} : Admite L x → P x d → Hojas (d+H) x s → Largo L H P x s
  | vuelta {x y : Nat} : Largo L H P x y → Largo L H P y x
  | unir {x y z : Nat} : Largo L H P x y → Largo L H P y z → Largo L H P x z

theorem fila (a : Admite L x) (q : Hojas H x s) : Red L H x s := by
  obtain ⟨_,b,w⟩ := a
  exact .hoja b w q

theorem exacta (m : 13≤h) (k : 6*h/5≤H)
    (f : ∀ a b, P a b → Reinicio H a b) :
    Capa (2^(h+1)) H P x y ↔ Largo (2^(h+1)) H P x y := by
  constructor
  · intro r
    induction r with
    | base q => exact .base q
    | par a p b c =>
      have e := (partir (f _ _ p)).mpr (Or.inr b)
      exact .unir (.vuelta (.mas a p e)) (.mas a p ((partir (f _ _ p)).mpr (Or.inr c)))
    | vuelta _ ih => exact .vuelta ih
    | unir _ _ ih ij => exact .unir ih ij
  intro r
  induction r with
  | base q => exact .base q
  | mas a p b =>
    rcases (partir (f _ _ p)).mp b with w|w
    · exact .base (fila a w)
    obtain ⟨s,q,e⟩ := toca a (f _ _ p) m k
    exact .unir (.base (fila a q)) (.par a p e w)
  | vuelta _ ih => exact .vuelta ih
  | unir _ _ ih ij => exact .unir ih ij

def Fuera (L x d : Nat) :=
  ∃ l j, x=9*l+2 ∧ Primero l j d ∧ ¬Admite L (9*j+2)

theorem salidas (m : 13≤h) (k : 6*h/5≤H) :
    Capa (2^(h+1)) H (Fuera (2^(h+1))) x y ↔
      Largo (2^(h+1)) H (Fuera (2^(h+1))) x y := by
  apply exacta m k
  rintro a b ⟨l,j,e,f,_⟩
  exact Or.inr ⟨l,j,e,f⟩

theorem dos (f : Primero l j t) : 2≤t := by
  obtain ⟨r,b,a,p,g,w⟩ := RegresoTotal.caracterizacion.mp ⟨_,f⟩
  rw [(univoco f (RegresoTotal.fecha g w)).1]
  omega

theorem prolongar (a : Admite (2^(h+1)) (9*l+2)) (f : Primero l j t)
    (m : 13≤h) (k : 6*h/5≤H) (p : Hojas (t+H) (9*l+2) s) :
    Largo (2^(h+1)) H (Fuera (2^(h+1))) (9*l+2) s := by
  by_cases b : Admite (2^(h+1)) (9*j+2)
  · rcases (partir (H:=H) (Or.inr ⟨l,j,rfl,f⟩ : Reinicio H (9*l+2) t)).mp p with w|w
    · exact .base (fila a w)
    rw [f.2.1] at w
    exact .base (.unir (enlace a f m k b) (fila b w))
  exact .mas a ⟨l,j,rfl,f,b⟩ p

theorem reloj (m : 13≤h) (k : 6*h/5≤H) (r : Red (2^(h+1)) (H+2) x y) :
    Capa (2^(h+1)) H (Fuera (2^(h+1))) x y := by
  apply (salidas m k).mpr
  induction r with
  | hoja b w p =>
    obtain ⟨j,a,⟨l,t,rfl,f⟩⟩ := clasificar ⟨_,b,w⟩
    obtain ⟨i,u,q⟩ := p
    have := dos f
    exact prolongar a f m k ⟨i,by omega,q⟩
  | vuelta _ ih => exact .vuelta ih
  | unir _ _ ih ij => exact .unir ih ij

theorem repetido (m : 13≤h) (k : 6*h/5≤H) (a : Fibra (2^(h+1)) j x)
    (g : Primero l j d) (p : Hojas H (9*l+2) s) (q : Hojas H (9*l+2) u) :
    Capa (2^(h+1)) H (Fuera (2^(h+1))) s u := by
  obtain ⟨w,b,t,rfl,f⟩ := a
  have transferir : ∀ r, Hojas H (9*l+2) r → Hojas (t+H) (9*b+2) r := by
    rintro r ⟨i,e,v⟩
    exact (ReinicioTotal.mismaFibra f g H).mpr ⟨i,by omega,v⟩
  exact (salidas m k).mpr (.unir (.vuelta (prolongar w f m k (transferir s p)))
    (prolongar w f m k (transferir u q)))

end CambioAltura
#print axioms CambioAltura.partir
#print axioms CambioAltura.toca
#print axioms CambioAltura.exacta
#print axioms CambioAltura.salidas
#print axioms CambioAltura.reloj
#print axioms CambioAltura.repetido
