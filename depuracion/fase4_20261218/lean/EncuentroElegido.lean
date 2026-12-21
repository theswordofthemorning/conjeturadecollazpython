import Altura

/-!
  Se elige el lado por dos bits de la parte impar. También se comparan
  los sitios de la canción anterior para la misma diferencia de relojes.
-/
namespace SegundaVuelta
open Salidas Cimas

variable {n x y z k u v s q f i j : ℕ}

def Borde (x y s : ℕ) : Prop :=
  iterar (s+1) x ≠ iterar (s+1) y ∧ iterar (s+2) x = iterar (s+2) y

theorem primero (hx : x+1=2^s*q) (hy : y+1=3*(x+1)) (h : (3^s*q)%4=3) :
    Borde x y s := by
  have e : y+1=2^s*(3*q) := by rw [mul_left_comm,←hx,hy]
  have h1 := subida s x q hx
  have h2 := subida s y (3*q) e
  rw [mul_left_comm] at h2
  constructor
  · rw [sumar,sumar s 1 y,iterar,iterar,iterar,iterar]
    have h3 : (iterar s x)%2=0 := by omega
    have h4 : (iterar s y)%2=0 := by omega
    simp only [T,h3,h4,ite_true]
    omega
  · rw [sumar,sumar s 2 y]
    exact juntas _ _ _ h1 h2 h

def porDerecha (s f : ℕ) : Prop := 3^s*f%4=1

instance (s f : ℕ) : Decidable (porDerecha s f) := inferInstanceAs (Decidable (3^s*f%4=1))

def elegido (k u s f : ℕ) :=
  if porDerecha s f then 4^k*u-1 else 4*(8^(k-1)*u)-7

def fecha (k s f : ℕ) :=
  if porDerecha s f then 2*k+4 else 3*k+3

theorem dosExtremos (hk : 3≤k) (hu : 0<u) (hp : 8^k*u<2*n) (he : 9^k*u=16*v+13) :
    (0<4^k*u-1 ∧ 4^k*u-1<n ∧ iterar (2*k+4) (4^k*u-1)=9*v+8) ∧
    (0<4*(8^(k-1)*u)-7 ∧ 4*(8^(k-1)*u)-7<n ∧ iterar (3*k+3) (4*(8^(k-1)*u)-7)=v) := by
  constructor
  · have h0 : 4≤4^k := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤k by omega)
    have h1 := Nat.mul_le_mul_left (4^k) hu
    have h2 := baja k u hk
    have h3 : 4^k*u-1+1=2^(2*k)*u := by
      rw [pow_mul]
      change _=4^k*u
      omega
    have ha := subida _ _ _ h3
    rw [pow_mul] at ha
    change iterar (2*k) (4^k*u-1)+1=9^k*u at ha
    refine ⟨by omega,by omega,?_⟩
    rw [sumar,iterar,paso (8*v+6) (by omega),iterar,paso (4*v+3) (by omega),
        iterar,paso (6*v+5) (by omega),iterar,paso (9*v+8) (by omega),iterar]
  · cases k with
    | zero => omega
    | succ h =>
      rw [pow_succ',mul_assoc] at hp he
      have h0 : 64≤8^h := Nat.pow_le_pow_right (by decide : 0<8) (show 2≤h by omega)
      have h1 := Nat.mul_le_mul_left (8^h) hu
      have h2 := (tresVisitas (p:=8^h*u) (q:=9^h*u) (a:=4*v+2) (show 2≤h by omega)
                    hu rfl rfl (by omega)).1
      simp only [Nat.add_sub_cancel]
      refine ⟨by omega,by omega,?_⟩
      rw [show 3*(h+1)+3=3*h+4+2 by omega,sumar,h2,iterar,paso (2*v) (by omega),
          iterar,paso v (by omega),iterar]

theorem eleccion (hk : 3≤k) (hu : 0<u) (hp : 8^k*u<2*n) (he : 9^k*u=16*v+13)
    (hv : v+1=2^s*q) (hf : q%4=f) (h : f=1 ∨ f=3) :
    0<elegido k u s f ∧ elegido k u s f<n ∧
    Borde (3*v+2) (iterar (fecha k s f) (elegido k u s f)) s := by
  obtain ⟨⟨a,b,c⟩,⟨d,e,g⟩⟩ := dosExtremos hk hu hp he
  have eq : (3^s*q)%4=(3^s*f)%4 := by
    rw [←hf,Nat.mul_mod_mod]
  unfold elegido fecha
  by_cases hd : porDerecha s f
  · rw [ite_eq_left hd,ite_eq_left hd,c]
    have hq : 3*v+2+1=2^s*(3*q) := by rw [mul_left_comm,←hv];omega
    unfold porDerecha at hd
    refine ⟨a,b,primero hq (by omega) ?_⟩
    rw [mul_left_comm,Nat.mul_mod,eq,hd]
  · rw [ite_eq_right hd,ite_eq_right hd,g]
    have hi : (3^s*q)%2=1 := by
      have hq : q%2=1 := by omega
      rw [Nat.mul_mod,hq,Nat.pow_mod]
      simp
    unfold porDerecha at hd
    have hb : Borde v (3*v+2) s := primero hv (by omega) (by omega)
    exact ⟨d,e,Ne.symm hb.1,hb.2.symm⟩

theorem reloj {m : ℕ} (hx : iterar i n=x) (hy : iterar j m=y) (e : Borde x y s) :
    iterar (i+(s+1)) n ≠ iterar (j+(s+1)) m ∧
    iterar (i+(s+2)) n = iterar (j+(s+2)) m := by
  rw [sumar,sumar j,sumar i,sumar j,hx,hy]
  exact e

#print axioms dosExtremos
#print axioms eleccion
#print axioms reloj
end SegundaVuelta
