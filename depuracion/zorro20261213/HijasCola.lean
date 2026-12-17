/- Cambios de un color elegido, en cualquiera de las dos hijas. -/
import ColaLazos

namespace HijasCola
open Ramas BandaLazo PasosLazo VecinasLazo Copa
variable {a b d x : Nat}

def Cubre (x b : Nat) := ∀ q, q%24=19 → 3*b≤16*q → q≤7108608*b →
  (Junta x (4*q-2) ↔ Junta x (4*q-1))

def Filtro (z p : Afin) := UnaClase.permite 12 11 p &&
  z.1≤16*p.1 && z.2≤16*p.2 && p.1≤6144*z.1 && p.2≤6144*z.2

theorem consultas {p z : Afin} {v : Nat} (h : Cubre x (valor z v))
    (e : Filtro z p=true) : Iguales (Color x) (valor p v) := by
  simp only [Filtro,UnaClase.permite,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨r,t⟩,i⟩,j⟩,k⟩,l⟩ := e
  have ii := Nat.mul_le_mul_right v i
  have kk := Nat.mul_le_mul_right v k
  rw [Nat.mul_assoc] at ii kk
  have g : valor p v%12=11 := by
    have u : 12 ∣ p.1*v :=
      Nat.dvd_trans (Nat.dvd_of_mod_eq_zero r) (Nat.dvd_mul_right _ v)
    rw [valor,Nat.add_mod,Nat.mod_eq_zero_of_dvd u,Nat.zero_add,Nat.mod_mod,t]
  apply Classical.byContradiction
  intro f
  obtain ⟨q,eq,lo,hi,ne⟩ := PuenteLazo.trasladar g (constante x _) (Nat.le_refl _) f
  unfold valor at *
  exact ne ((borde (by omega) x).mpr (h q eq (by omega) (by omega)))

def Hoja (d a b : Nat) := ∀ v x, Cubre x (2*(a*v+b)-d) →
  (Color x (a*v+b) ↔ Color x (2*(a*v+b)-d))

theorem cert (h : d≤2*b) (qs : List Afin)
    (e : valido (Filtro (2*a,2*b-d)) (a,b) (2*a,2*b-d) qs=true)
    (c : ((a,b)::(2*a,2*b-d)::qs).all (Dentro 36864 (2*a,2*b-d))=true) :
    Hoja d a b := by
  intro v x r
  have w : valor (2*a,2*b-d) v=2*(a*v+b)-d := by
    simp only [valor,Nat.mul_assoc]
    omega
  rw [←w] at r ⊢
  have hz : Vale (Filtro (2*a,2*b-d)) (Color x) v :=
    fun _ _ s => consultas r s
  exact camino (constante x _) hz e (origen:=(2*a,2*b-d)) (k:=36864) (Nat.le_refl _) c

theorem partir (l : Hoja d (2*a) b) (r : Hoja d (2*a) (b+a)) : Hoja d a b := by
  intro v x t
  rcases ramas_paridad a b v with e|e <;> rw [e] at t ⊢
  · exact l _ x t
  · exact r _ x t

def Tabla (d m : Nat) := ∀ b, 0<b → b≤m → Hoja d m b

theorem tabla {m : Nat} (t : Tabla d m) (p : 0<m) (g : 0<a)
    (e : b=2*a-d) (h : Cubre x b) : Color x a ↔ Color x b := by
  have w : (a-1)%m<m := Nat.mod_lt _ p
  have u : m*((a-1)/m)+((a-1)%m+1)=a := by
    have := Nat.mod_add_div (a-1) m
    omega
  have z := t ((a-1)%m+1) (by omega) (by omega) ((a-1)/m) x
  rw [u,←e] at z
  exact z h

theorem cambio (par : Tabla 0 12) (impar : Tabla 1 36) (p : 0<b)
    (f : ¬(Color x ((b+1)/2) ↔ Color x b)) :
    ∃ q, q%24=19 ∧ 3*b≤16*q ∧ q≤7108608*b ∧
      ¬(Junta x (4*q-2) ↔ Junta x (4*q-1)) := by
  apply Classical.byContradiction
  intro h
  have c : Cubre x b := fun q r l u =>
    Classical.byContradiction (fun g => h ⟨q,r,l,u,g⟩)
  apply f
  by_cases e : b%2=0
  · exact tabla par (by decide) (by omega) (by omega) c
  exact tabla impar (by decide) (by omega) (by omega) c

#print axioms cert
#print axioms cambio
end HijasCola
