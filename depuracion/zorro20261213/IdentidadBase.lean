/- Igualdad con el representante exacto del padre 212383.
   Sólo se necesitan los módulos de QuinceMenos. -/
import QuinceMenos
namespace IdentidadBase
open Salidas QuinceMenos IgualdadIdentitaria

def n (t : Nat) := 212383 + 589824*t
def X (t : Nat) := 574085 + 1594323*t

theorem entrada (t : Nat) : iterar 16 (n t) = X t :=
  afin (k:=16) (r:=212383) (s:=11) (x:=574085) (by decide +kernel) 9 t

theorem mitades (k y : Nat) : iterar k (2^k*y) = y := by
  induction k with
  | zero => simp [iterar]
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,iterar,Salidas.paso (2^k*y) (by omega),ih]

theorem vista {k y : Nat} (v : (2^k*y)%1594323 = 574085) :
    iterar (16+k) (n ((2^k*y)/1594323)) = y := by
  have h := Nat.mod_add_div (2^k*y) 1594323
  rw [v] at h
  rw [sumar,entrada,X,h,mitades]

set_option exponentiation.threshold 1062882 in
theorem potencia (u : Nat) :
    (2^(130837+1062882*u)*212383)%1594323 = 574085 := by
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm (2^130837),Nat.mul_assoc,Nat.mul_mod,
      Nat.pow_mod (2^1062882), show 2^1062882%1594323 = 1 by decide +kernel,
      Nat.one_pow,Nat.mod_eq_of_lt (by decide : 1 < 1594323),Nat.one_mul,Nat.mod_mod]

def indice (u : Nat) := (2^(130837+1062882*u)*212383)/1594323

theorem recta (u : Nat) :
    iterar (16+(130837+1062882*u)) (n (indice u)) = 212383 :=
  vista (potencia u)

theorem mayor {i j : Nat} (h : i < j) (a : i%1594323 = 574085)
    (b : j%1594323 = 574085) : i / 1594323 < j / 1594323 := by
  have u := Nat.mod_add_div i 1594323
  have v := Nat.mod_add_div j 1594323
  omega

theorem crece {a b : Nat} (h : a < b) : indice a < indice b := by
  have p := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (a:=2)
    (m:=130837+1062882*a) (n:=130837+1062882*b) (by decide) (by omega))
    (by decide : 0 < 212383)
  exact mayor p (potencia a) (potencia b)

theorem ejemplos :
    iterar 197 (n 88024) = 212383 ∧ iterar 60 (n 13229067) = 212383 ∧
    iterar 82 (n 143220) = 212383 := by decide +kernel

theorem base : LlegaA1 212383 := ⟨204,by decide +kernel⟩

theorem directo (u : Nat) : Identicos (n (indice u)) 212383 :=
  encuentro (i:=16+(130837+1062882*u)) (j:=0) (recta u)

theorem llegada (u : Nat) : LlegaA1 (n (indice u)) :=
  (mismo_destino (directo u)).mpr base

/- Levantar el exponente una cifra ternaria a la vez. -/
theorem cifra (a d b : Nat) :
    (a+b*d)%(3*d) = (a%d+((a/d+b)%3)*d)%(3*d) := by
  have e : a+b*d = (a%d+((a/d+b)%3)*d) + (3*d)*((a/d+b)/3) := by
    calc
      _ = a%d + (a/d+b)*d := by
        rw [Nat.add_mul,Nat.mul_comm (a/d) d,←Nat.add_assoc,Nat.mod_add_div]
      _ = _ := by
        have t := congrArg (fun z => a%d+z*d) (Nat.mod_add_div (a/d+b) 3).symm
        rw [Nat.add_mul ((a/d+b)%3),←Nat.add_assoc,Nat.mul_assoc 3, Nat.mul_comm ((a/d+b)/3) d,
          ←Nat.mul_assoc 3] at t
        exact t
  rw [e,Nat.add_mul_mod_self_left]

theorem avance {y p d : Nat} (pos : 0 < d) (u : y%3=2)
    (h : (2^p)%(3*d) = d+1) :
    (2^p*y)%(3*d) = (y+2*d)%(3*d) := by
  calc
    _ = ((d+1)*y)%(3*d) := by
      have hd : d+1 < 3*d := by omega
      exact (Nat.mul_mod _ _ _).trans ((congrArg (fun b => (b*(y%(3*d)))%(3*d))
        (h.trans (Nat.mod_eq_of_lt hd).symm)).trans (Nat.mul_mod _ _ _).symm)
    _ = (y+2*d+(3*d)*(y/3))%(3*d) := by
      have hu := Nat.mod_add_div y 3
      rw [u] at hu
      have l : (d+1)*y = y+2*d+(3*d)*(y/3) := by
        have e : y*d = 2*d+(3*d)*(y/3) := by
          conv => lhs; rw [←hu]
          rw [Nat.add_mul,Nat.mul_assoc 3,Nat.mul_comm (y/3) d,←Nat.mul_assoc 3]
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm d y,e]
        omega
      rw [l]
    _ = _ := Nat.add_mul_mod_self_left _ _ _

def Tiene (d p y : Nat) : Prop := ∃ j, j < p ∧ (2^j*y)%d = 574085%d

theorem eleva {d p y : Nat} (hd : 3 ∣ d) (pos : 0 < d)
    (hp : (2^p)%(3*d) = d+1) (h : Tiene d p y) : Tiene (3*d) (3*p) y := by
  obtain ⟨j,l,h⟩ := h
  let a := 2^j*y
  change a%d = 574085%d at h
  have hu : a%3 = 2 := by
    rw [← Nat.mod_mod_of_dvd a hd,h,Nat.mod_mod_of_dvd 574085 hd]
  have e := avance pos hu hp
  have hv : (2^p*a)%3 = 2 := by
    rw [← Nat.mod_mod_of_dvd (2^p*a) (Nat.dvd_mul_right 3 d), e,
        Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 3 d),Nat.add_mod,hu]
    obtain ⟨k,rfl⟩ := hd
    omega
  have f := avance pos hv hp
  rw [← Nat.mod_add_mod (2^p*a), e,Nat.mod_add_mod] at f
  rw [show a+2*d+2*d = a+4*d by omega] at f
  have casos : (a/d+0)%3 = (574085/d+0)%3 ∨ (a/d+2)%3 = (574085/d+0)%3 ∨
      (a/d+4)%3 = (574085/d+0)%3 := by omega
  have fin (b : Nat) (hb : (a/d+b)%3 = (574085/d+0)%3) :
      (a+b*d)%(3*d) = 574085%(3*d) := by
    rw [cifra,h,hb,←cifra,Nat.zero_mul,Nat.add_zero]
  rcases casos with hb|hb|hb
  · refine ⟨j,by omega,?_⟩
    simpa only [Nat.zero_mul,Nat.add_zero] using fin 0 hb
  · refine ⟨p+j,by omega,?_⟩
    rw [Nat.pow_add,Nat.mul_assoc]
    exact e.trans (fin 2 hb)
  · refine ⟨p+(p+j),by omega,?_⟩
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc]
    exact f.trans (fin 4 hb)


theorem unidades {y : Nat} (u : y%3≠0) : Tiene 1594323 1062882 y := by
  have h0 : Tiene 3 2 y := by
    by_cases a : y%3=2
    · exact ⟨0,by decide,by rw [Nat.pow_zero,Nat.one_mul,a]⟩
    · refine ⟨1,by decide,?_⟩
      rw [Nat.pow_one]
      omega
  have h1 := eleva (d:=3) (p:=2) (by decide) (by decide) (by decide +kernel) h0
  have h2 := eleva (d:=9) (p:=6) (by decide) (by decide) (by decide +kernel) h1
  have h3 := eleva (d:=27) (p:=18) (by decide) (by decide) (by decide +kernel) h2
  have h4 := eleva (d:=81) (p:=54) (by decide) (by decide) (by decide +kernel) h3
  have h5 := eleva (d:=243) (p:=162) (by decide) (by decide) (by decide +kernel) h4
  have h6 := eleva (d:=729) (p:=486) (by decide) (by decide) (by decide +kernel) h5
  have h7 := eleva (d:=2187) (p:=1458) (by decide) (by decide) (by decide +kernel) h6
  have h8 := eleva (d:=6561) (p:=4374) (by decide) (by decide) (by decide +kernel) h7
  have h9 := eleva (d:=19683) (p:=13122) (by decide) (by decide) (by decide +kernel) h8
  have h10 := eleva (d:=59049) (p:=39366) (by decide) (by decide) (by decide +kernel) h9
  have h11 := eleva (d:=177147) (p:=118098) (by decide) (by decide) (by decide +kernel) h10
  have h12 := eleva (d:=531441) (p:=354294) (by decide) (by decide) (by decide +kernel) h11
  exact h12

theorem representante {y : Nat} (hy : y%3≠0) :
    ∃ t j, j < 1062882 ∧ iterar (16+j) (n t) = y := by
  obtain ⟨j,h,e⟩ := unidades hy
  exact ⟨_,j,h,vista e⟩

theorem unidad (y : Nat) (hy : 0 < y) : ∃ z, z%3≠0 ∧ Identicos y z := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases p : y%2 = 0
    · obtain ⟨z,h,e⟩ := ih (y/2) (by omega) (by omega)
      exact ⟨z,h,identicos_trans (m:=y/2) ⟨1,0,paso_par p⟩ e⟩
    · exact ⟨3*y+1,by omega,1,0,paso_impar (n:=y) (by omega)⟩

theorem todas (y : Nat) (hy : 0 < y) : ∃ t, Identicos y (n t) := by
  obtain ⟨z,h,e⟩ := unidad y hy
  obtain ⟨t,j,_,v⟩ := representante h
  exact ⟨t,identicos_trans e (identicos_symm (encuentro (i:=16+j) (j:=0) v))⟩

theorem objetivo : (∀ t, Identicos (n t) 212383) ↔ Collatz := by
  constructor
  · intro h y hy
    obtain ⟨t,e⟩ := todas y hy
    exact (mismo_destino (identicos_trans e (h t))).mpr base
  · intro h t
    exact identicos_trans ((llega_a_1_iff _).mp (h (n t) (by unfold n; omega)))
      (identicos_symm ((llega_a_1_iff _).mp base))

#print axioms entrada
#print axioms recta
#print axioms crece
#print axioms ejemplos
#print axioms llegada
#print axioms representante
#print axioms todas
#print axioms objetivo
end IdentidadBase
