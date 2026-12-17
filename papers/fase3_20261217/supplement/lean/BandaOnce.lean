/- De las reuniones en una clase y una franja a todas las reuniones en otra. -/
import IndiceOnce
namespace IndiceOnce.Franja
open Banda Ramas Copa
set_option maxHeartbeats 1000000

def Zona (Y : Nat) := ∀ q, q%12=11 → Y≤q → q≤18874368*Y → Pregunta q

def Sirve (n p : Afin) : Bool :=
  UnaClase.permite 12 11 p && n.1 ≤ 4*p.1 && n.2 ≤ 4*p.2 &&
  p.1 ≤ 12288*n.1 && p.2 ≤ 12288*n.2

theorem aceptar {Y v : Nat} {n : Afin} (h : Zona Y)
    (l : 4*Y ≤ valor n v) (u : valor n v ≤ 1536*Y) : Acepta (Sirve n) v := by
  intro p _ e
  simp only [Sirve,UnaClase.permite,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,a⟩,b⟩,c⟩,d⟩ := e
  have hm : 12 ∣ p.1*v :=
    Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_mul_right _ v)
  have aa := Nat.mul_le_mul_right v a
  have cc := Nat.mul_le_mul_right v c
  rw [Nat.mul_assoc] at aa cc
  apply h
  · rw [valor,Nat.add_mod,Nat.mod_eq_zero_of_dvd hm,Nat.zero_add,Nat.mod_mod,h2]
  · unfold valor at *
    omega
  · unfold valor at *
    omega

def Hoja (a b : Nat) := ∀ Y v, Zona Y → 4*Y≤a*v+b → a*v+b≤1536*Y → Pregunta (a*v+b)

theorem cert {a b : Nat} (qs : List Afin)
    (e : valido (Sirve (a,b)) (a,b) (2*a,2*b) qs=true) : Hoja a b := by
  intro Y v h l u
  have z := encadenar (a,b) (2*a,2*b) v qs (aceptar (n:=(a,b)) h l u) e
  simpa only [Pregunta,valor,Nat.mul_assoc,Nat.mul_add] using z

theorem partir {a b : Nat} (l : Hoja (2*a) b) (u : Hoja (2*a) (b+a)) :
    Hoja a b := by
  intro Y v h hi hs
  rcases ramas_paridad a b v with e|e <;> rw [e] at hi hs ⊢
  · exact l Y _ h hi hs
  · exact u Y _ h hi hs

def Tabla := ∀ b, 0<b → b≤12 → Hoja 12 b

theorem hasta (c : Tabla) {Y : Nat} (hy : 0<Y) (h : Zona Y) :
    ∀ n, 0<n → n≤288*Y → Llega n := by
  have hh : Hipotesis (4*Y) := by
    intro a l u
    let b := (a-1)%12+1
    have e : 12*((a-1)/12)+b=a := by unfold b; omega
    have z := c b (by unfold b; omega) (by unfold b; omega) Y ((a-1)/12) h
    rw [e] at z
    exact z l (by omega)
  exact fun n hn hu => Banda.hasta (by omega) hh n hn (by omega)

theorem bandas (c : Tabla) : UnaClase.Todas ↔ ∀ K, ∃ Y, K≤Y ∧ Zona Y := by
  constructor
  · intro h K
    exact ⟨K,Nat.le_refl _,fun q hq _ _ => UnaClase.reunion h (by omega) (by omega)⟩
  intro h n hn
  obtain ⟨Y,l,z⟩ := h n
  exact hasta c (by omega) z n hn (by omega)

theorem fuera (c : Tabla) {Y n : Nat} (hn : 0<n) (h : ¬Llega n) (e : n≤288*Y) :
    ∃ q, q%12=11 ∧ Y≤q ∧ q≤18874368*Y ∧ ¬Pregunta q := by
  apply Classical.byContradiction
  intro j
  apply h
  apply hasta c (by omega) _ n hn e
  intro q r l u
  exact Classical.byContradiction (fun f => j ⟨q,r,l,u,f⟩)

#print axioms cert
#print axioms bandas
#print axioms fuera
end IndiceOnce.Franja
