/- Una consulta para la hija 2a−1 debe proceder de [a/8,4096a]. -/
import BandaOnce
namespace IndiceOnce.Hijas
open Banda Ramas
set_option maxHeartbeats 1000000

def Zona (a : Nat) := ∀ q, q%12=11 → a≤8*q → q≤4096*a → Pregunta q

def Sirve (n p : Afin) : Bool :=
  UnaClase.permite 12 11 p && n.1 ≤ 8*p.1 && n.2 ≤ 8*p.2 &&
  p.1 ≤ 4096*n.1 && p.2 ≤ 4096*n.2

theorem aceptar {v : Nat} {n : Afin} (h : Zona (valor n v)) : Acepta (Sirve n) v := by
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

def Hoja (a b : Nat) := ∀ v, Zona (a*v+b) → Une (a*v+b) (2*(a*v+b)-1)

theorem cert {a b : Nat} (hb : 0<b) (qs : List Afin)
    (e : valido (Sirve (a,b)) (a,b) (2*a,2*b-1) qs=true) : Hoja a b := by
  intro v h
  have z := encadenar (a,b) (2*a,2*b-1) v qs (aceptar (n:=(a,b)) h) e
  simp only [valor,Nat.mul_assoc] at z
  rw [show 2*(a*v+b)-1=2*(a*v)+(2*b-1) by omega]
  exact z

theorem partir {a b : Nat} (l : Hoja (2*a) b) (u : Hoja (2*a) (b+a)) :
    Hoja a b := by
  intro v h
  rcases ramas_paridad a b v with e|e <;> rw [e] at h ⊢
  · exact l _ h
  · exact u _ h

def Tabla := ∀ b, 0<b → b≤36 → Hoja 36 b

theorem impar (c : Tabla) {a : Nat} (ha : 0<a) (h : Zona a) : Une a (2*a-1) := by
  let b := (a-1)%36+1
  have e : 36*((a-1)/36)+b=a := by unfold b; omega
  have z := c b (by unfold b; omega) (by unfold b; omega) ((a-1)/36)
  rw [e] at z
  exact z h

theorem recupera {u v w x : Nat} (p : 0<u) (e : u*v+x=u*w+x) : v=w :=
  Nat.eq_of_mul_eq_mul_left p (Nat.add_right_cancel e)

#print axioms cert
#print axioms impar
#print axioms recupera
end IndiceOnce.Hijas
