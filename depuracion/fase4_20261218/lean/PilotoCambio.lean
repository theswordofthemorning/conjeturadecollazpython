import CerrarVisita

/- Dos cálculos concretos por el núcleo. En el pequeño se incluye
   la exclusión de cualquier visitante anterior, sin plazo. -/
namespace PilotoCambio
open Salidas RelojLocal CerrarVisita
set_option maxHeartbeats 0
set_option maxRecDepth 60000

def evita (f : Mapa) (v w : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1,y => (y != v && y != w) && evita f v w n (f y)

theorem limpia {f : Mapa} {v w x n : Nat} (h : evita f v w n x=true) :
    ∀ t<n, ruta f t x≠v ∧ ruta f t x≠w := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    simp only [evita,Bool.and_eq_true,bne_iff_ne] at h
    intro t u
    cases t with
    | zero => exact h.1
    | succ t =>
      rw [show t+1=1+t by omega,suma]
      exact ih h.2 _ (by omega)

theorem corto : ∀ i : Fin 26, evita T 283 283 16 (i.val+1) &&
    (ruta T 16 (i.val+1) == 1 || ruta T 16 (i.val+1) == 2) := by decide +kernel

theorem final {y : Nat} (h : y=1 ∨ y=2) (k : Nat) :
    ruta T k y=1 ∨ ruta T k y=2 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [ruta]
    rcases ih with a|a <;> rw [a] <;> decide

theorem primero : espera T 27 30 := by
  rintro ⟨_,y,k,a,b,_,e⟩
  have h:=corto ⟨y-1,by omega⟩
  simp only [show y-1+1=y by omega,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  rw [show ruta T 30 27=283 by decide +kernel] at e
  by_cases u : k<16
  · exact (limpia h.1 k u).1 e
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 16≤k by omega)
  rw [suma] at e
  have := final h.2 t
  omega

def g := cambio T 283 285

theorem pequeno : minimo g 27 ∧ ruta g 27 283=283 ∧
    ∀ y,0<y → y<27 → ∀ n,ruta g n y=ruta T n y := by
  exact cerrar (i:=6) (d:=2) primero (by decide +kernel) (by decide)
    (by decide +kernel)
    (limpia (by decide +kernel)) (limpia (by decide +kernel))

theorem antes (t : Nat) (a : 0<t) (b : t<27) : ruta g t 283≠283 := by
  have h:=limpia (f:=g) (v:=283) (w:=283) (x:=g 283) (n:=26) (by decide +kernel)
  rw [show t=1+(t-1) by omega,suma]
  exact (h (t-1) (by omega)).1

def x := 1200991791
def v := 1188242748157
def w := 1185764128701
def G := cambio T v w

theorem grande (h : espera T x 185) : minimo G x ∧ ruta G 84 v=v ∧
    ∀ y,0<y → y<x → ∀ n,ruta G n y=ruta T n y := by
  exact cerrar (i:=104) (d:=2) h (by decide +kernel) (by decide)
    (by decide +kernel)
    (limpia (by decide +kernel)) (limpia (by decide +kernel))

theorem periodo (t : Nat) (a : 0<t) (b : t<84) : ruta G t v≠v := by
  have h:=limpia (f:=G) (v:=v) (w:=v) (x:=G v) (n:=83) (by decide +kernel)
  rw [show t=1+(t-1) by omega,suma]
  exact (h (t-1) (by omega)).1

theorem superior {y : Nat} (h : 1782364122236<y) (j d : Nat) :
    llega G y j d ↔ llega T y j d :=
  interior (v:=v) (w:=w) posT (by decide) (by decide) (by omega)
    (by rw [show T v=1782364122236 by decide]; exact h)
    (by rw [show T w=1778646193052 by decide]; omega) j d

#print axioms corto
#print axioms primero
#print axioms pequeno
#print axioms antes
#print axioms grande
#print axioms periodo
#print axioms superior
end PilotoCambio
