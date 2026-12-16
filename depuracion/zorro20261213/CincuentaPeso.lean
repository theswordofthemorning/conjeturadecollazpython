/- Una clase donde la garantía por huellas es estrictamente más amplia
   que la obtenida por corte y visita a extremos de índices menores. -/
import CotaPeso
namespace CincuentaPeso
open Salidas TresUnos EntradaDirecta HuellaPrefijo VecinasPrefijo FiltroPeso
open ClasePeso ContinuidadPeso UmbralPeso InduccionTresClases InduccionVecinas

theorem cincuenta {k a i H : Nat} (l : i≤H) (p : iterar i a%2=0)
    (r : iterar i a%81=50) (s : 2*iterar i a+1<81*k+20) : Apoyada k H a := by
  let z := iterar i a
  change z%2=0 at p
  change z%81=50 at r
  change 2*z+1<81*k+20 at s
  by_cases h : z%4=2
  · have f : FinImpar z (z+1) := ⟨0,z+1,by omega,by omega,by omega⟩
    have m : Desde z (2*z+1) :=
      ⟨0,z,.fin _,Or.inr (Or.inr ⟨rfl,z+1,f,by omega⟩)⟩
    exact ⟨(2*z+1)/81,2*z+1,by omega,Or.inr (by omega),2*z+1,⟨i,l,m⟩,
      0,Nat.zero_le _,base _⟩
  let u := (z-2)/6
  let v := (z-5)/9
  have g : Baja z (z/2) := Or.inl ⟨p,rfl⟩
  have q : Baja (z/2) (z/4) := Or.inl ⟨by omega,by omega⟩
  have n : Baja (z/4) u :=
    Or.inr (Or.inr (Or.inl ⟨by omega,by unfold u; omega⟩))
  have w : Baja u v :=
    Or.inr (Or.inr (Or.inl ⟨by unfold u; omega,by unfold u v; omega⟩))
  have d : 2*(v+1)≤9*k+2 := by unfold v; omega
  obtain ⟨b,t,m,c⟩ := anterior (z:=v) (by unfold v; omega)
  exact ⟨b/9,b,by omega,Or.inl (by omega),b,⟨i,l,bajar g (bajar q (bajar n (bajar w t)))⟩,
    0,Nat.zero_le _,base _⟩

def origen (t : Nat) := 98236501+2^63*t
def lugar (t : Nat) := 2330804534+2*3^42*t

theorem imagen (t : Nat) :
    iterar 62 (9*origen t+2)=lugar t ∧ iterar 62 (81*origen t+20)=lugar t := by
  have e : iterar 62 (9*98236501+2)=2330804534 ∧ peso 62 (9*98236501+2)=40 ∧
      iterar 62 (81*98236501+20)=2330804534 ∧ peso 62 (81*98236501+20)=38 :=
    by decide +kernel
  rw [show 9*origen t+2=9*98236501+2+2^62*(18*t) by unfold origen; omega,
      show 81*origen t+20=81*98236501+20+2^62*(162*t) by unfold origen; omega,
      trasladar,trasladar,e.1,e.2.1,e.2.2.1,e.2.2.2]
  unfold lugar
  constructor <;> omega

theorem dos (t : Nat) {H : Nat} (l : 62≤H) :
    Apoyada (origen t) H (9*origen t+2) ∧ Apoyada (origen t) H (81*origen t+20) := by
  have h : ∀ a, iterar 62 a=lugar t → Apoyada (origen t) H a := by
    intro a e
    apply cincuenta l <;> rw [e] <;> unfold lugar <;> try unfold origen
    all_goals omega
  exact ⟨h _ (imagen t).1,h _ (imagen t).2⟩

theorem uniforme {t : Nat} (h : 0<t) : Completa (origen t) (plazo (origen t)) := by
  have g : 2^63≤origen t := by unfold origen; omega
  have p := (Nat.le_log2 (by omega)).mpr g
  have q := Nat.le_max_right 20 (origen t).log2
  apply Or.inl
  exact dos t (by unfold plazo altura; omega)

theorem infinitos (M : Nat) : ∃ t, 0<t ∧ M<origen t ∧ Completa (origen t) (plazo (origen t)) ∧
    ¬MinimosPeso.Regla (origen t) := by
  have r : ¬Dos 2997 48 := by decide +kernel
  obtain ⟨t,p,h,w⟩ := contraejemplo r M
  change ¬MinimosPeso.Regla (k (2997+2^48*t)) at w
  rw [periodo] at h w
  exact ⟨t,p,h,uniforme p,w⟩

#print axioms cincuenta
#print axioms imagen
#print axioms dos
#print axioms uniforme
#print axioms infinitos
set_option maxRecDepth 7000 in
set_option maxHeartbeats 8000000 in
theorem ejemplo : origen 128=1180591620717509539925 ∧ plazo (origen 128)=84 ∧
    Completa (origen 128) (plazo (origen 128)) ∧ ¬MinimosPeso.Regla (origen 128) := by
  let a := 2997+2^55
  have g : 1048576≤k a := by decide +kernel
  have e : origen 128=k a := by decide +kernel
  have h : plazo (k a)=15+69 := by decide +kernel
  have n : a%9≠5 ∧ ¬Hay a 69 := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,uniforme (by decide),?_⟩
  rw [e]
  unfold MinimosPeso.Regla
  rw [h]
  change ¬(Real (k a) (x a) (15+69) ∨ Real (k a) (y a) (15+69))
  have t := real (J:=69) g (by decide)
  rw [t.1,t.2]
  exact fun q => q.elim (fun w => w.elim n.1 n.2) n.2

#print axioms ejemplo
end CincuentaPeso
