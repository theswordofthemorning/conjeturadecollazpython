import RedondeoSeis
import TresSitios

/-! Construcción independiente del padre. El parámetro a es el socio que
precede a una racha común de s impares. -/
namespace SocioTardio
open Salidas Reinicios FechaImpar BandaImpar TresSitios
set_option maxHeartbeats 16000000

variable {n t s a u m j z : Nat}

theorem alto (tam : 8*n≤9*a) (l : 2≤s) (tr : Todo s a z) :
    2*n≤z ∧ z%3=2 := by
  have g : 9*(a+1)≤4*(z+1) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=r))
    have f : 2^r*(4*(z+1))=3^r*(9*(a+1)) := by
      unfold Todo at tr
      rw [Nat.add_comm,Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc] at tr
      exact tr
    rw [f]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have c : (2^s*(z+1))%3=0 := by
    obtain ⟨r,rfl⟩ : ∃ r, s=r+1 := ⟨s-1,by omega⟩
    rw [tr,Nat.pow_succ,Nat.mul_right_comm]
    omega
  have := RachaInversa.tres c
  omega

theorem minimo (tam : 3*n≤4*a) (tr : Todo s a z)
    (mn : m<n) (eq : iterar j m=z) (p : peso j m≤s) :
    m=a ∧ j=s ∧ peso j m=s := by
  have w : peso j m=s := by
    by_cases e : peso j m=s
    · exact e
    obtain ⟨r,f⟩ : ∃ r, s=r+1 := ⟨s-1,by omega⟩
    have b := RachaInversa.crece m j (show peso j m≤r by omega)
    rw [eq] at b
    have h := Nat.mul_le_mul_left 2 b
    have g : 3^r*(3*(a+1))≤3^r*(2*(m+1)) := by
      unfold Todo at tr
      rw [f,Nat.pow_succ,Nat.mul_comm (2^r),Nat.mul_assoc,Nat.pow_succ,Nat.mul_assoc (3^r)] at tr
      rw [← tr,Nat.mul_left_comm (3^r)]
      exact h
    have := Nat.le_of_mul_le_mul_left g (Nat.pow_pos (by decide))
    omega
  have t := CuatroImpares.cota_peso j m
  obtain ⟨d,f⟩ : ∃ d, j=s+d := ⟨j-s,by omega⟩
  have b := RedondeoSeis.cota (m:=m) (j:=j) (d:=d) (by omega)
  have g : 2^d*a≤m := by
    rw [eq,w,f,Nat.pow_add,Nat.mul_comm (2^s),Nat.mul_assoc,tr,Nat.mul_left_comm (2^d)] at b
    have x := Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide))
    rw [Nat.mul_add,Nat.mul_one] at x
    omega
  have dd : d=0 := by
    by_cases e : d=0
    · exact e
    have c := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤d by omega))
    omega
  rw [dd,Nat.pow_zero,Nat.one_mul] at g
  have h := Precio.inferior j m
  rw [w,eq,show j=s by omega] at h
  unfold Todo at tr
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add (3^s),Nat.mul_one] at tr
  have f' : m<a+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^s)
    rw [Nat.mul_add,Nat.mul_one]
    have : 0<2^s := Nat.pow_pos (by decide)
    omega
  omega

theorem alto_derecho (tam : 3*n≤4*a) (tr : Todo s a (4*u+2)) (mn : m<n)
    (eq : iterar j m=3*(3*u+2)+2) :
    s+1<peso j m := by
  by_cases p : s+1<peso j m
  · exact p
  have b := RachaInversa.crece m j (show peso j m≤s+1 by omega)
  rw [eq,Nat.pow_succ,Nat.pow_succ] at b
  have x := Nat.mul_le_mul_left (3^s) (show 3*(m+1)≤4*a by omega)
  have y := Nat.pow_pos (n:=s) (by decide : 0<3)
  unfold Todo at tr
  rw [Nat.mul_assoc,Nat.mul_assoc (3^s)] at b
  rw [show 2*(3*(3*u+2)+2+1)=4*(4*u+2+1)+(2*u+6) by omega,Nat.mul_add,
    Nat.mul_left_comm (2^s) 4,tr] at b
  rw [Nat.mul_left_comm (3^s) 4] at x
  rw [Nat.mul_add (3^s),Nat.mul_one] at b
  omega

end SocioTardio

namespace SocioTardio
open Salidas Reinicios FechaImpar BandaImpar TresSitios
set_option maxHeartbeats 16000000
variable {n t s a u m j z : Nat}

def SinPar (n y : Nat) := ¬ Menor n y ∧ ¬ Menor n (3*y+2)

theorem mitad (prev : ¬ Menor n (2*z)) (c : z%3=1) (tam : n≤z) :
    ¬ Menor n z := by
  rintro ⟨m,j,p,l,h⟩
  obtain ⟨i,_,f,_⟩ := OptimaSeis.mitad h l tam c
  exact prev ⟨m,i,p,l,f⟩

theorem sin_antes (an : SinPar n (3*(4*u+2)+2)) (g : 2*n≤4*u+2) :
    ¬ Abre n (6*u+4) := by
  obtain ⟨a,b⟩ := an
  rw [show 3*(3*(4*u+2)+2)+2=2*(3*(6*u+4)+1) by omega] at b
  rw [show 3*(4*u+2)+2=2*(6*u+4) by omega] at a
  rintro (c|⟨_,_,c⟩)
  · exact mitad a (by omega) (by omega) c
  rw [show (6*u+4)%3=1 by omega] at c
  exact mitad b (by omega) (by omega) c

theorem uno (an : SinPar n (3*(4*u+2)+2)) (tam : 8*n≤9*a)
    (tr : Todo s a (4*u+2)) (l : 2≤s) (p : 0<m) (mn : m<n)
    (eq : iterar j m=3*u+2) :
    (m=a ∧ j=s+2 ∧ peso j m=s+1) ∨ (s+2<j ∧ s+1<peso j m) := by
  have g := alto tam l tr
  cases j with
  | zero => rw [iterar] at eq; omega
  | succ j =>
    rw [ultimo,T] at eq
    rw [peso_ultimo]
    split at eq
    · have b : iterar j m=6*u+4 := by omega
      exact False.elim (sin_antes an g.1 (Or.inl ⟨m,j,p,mn,b⟩))
    have h : iterar j m=2*u+1 := by omega
    obtain ⟨i,hi,f,c⟩ := OptimaSeis.mitad h mn (by omega) (by omega)
    rw [show 2*(2*u+1)=4*u+2 by omega] at f
    by_cases w : peso i m≤s
    · have := minimo (by omega) tr mn f w
      exact Or.inl (by omega)
    have := CuatroImpares.cota_peso i m
    exact Or.inr (by omega)

theorem cita (base : iterar t n=3*a+2) (tr : Todo s a (4*u+2)) :
    iterar (t+s+1) n=6*u+4 ∧ iterar (t+s+2) n=3*u+2 ∧
    iterar (s+2) a=3*u+2 ∧ peso (s+2) a=s+1 := by
  have h : T (3*(4*u+2)+2)=6*u+4 := by unfold T; split <;> omega
  have h' : T (6*u+4)=3*u+2 := by unfold T; split <;> omega
  have m : T (4*u+2)=2*u+1 := by unfold T; split <;> omega
  have m' : T (2*u+1)=3*u+2 := by unfold T; split <;> omega
  have z := sigue (derecha tr)
  have c := sigue tr
  rw [ultimo,sumar,base,z.1,h,show t+s+2=t+s+1+1 by omega,ultimo,ultimo,sumar,base,z.1,h,h',
      show s+2=s+1+1 by omega,ultimo,ultimo,c.1,m,m',peso_ultimo,peso_ultimo,c.2,c.1,ultimo,c.1,m]
  omega

theorem primera (base : iterar t n=3*a+2) (tam : 8*n≤9*a) (p : 0<a) (mn : a<n)
    (tr : Todo s a (4*u+2)) (l : 2≤s) (an : SinPar n (3*(4*u+2)+2)) :
    let h := t+s+2
    (∀ i, i<h → ¬Abre n (iterar i n)) ∧
    (0<a ∧ a<n ∧ iterar (s+2) a=iterar h n ∧ peso (s+2) a=s+1) ∧
    (∀ m j, 0<m → m<n → iterar j m=iterar h n →
      (m=a ∧ j=s+2 ∧ peso j m=s+1) ∨ (s+2<j ∧ s+1<peso j m)) ∧
    (∀ m j, m<n → iterar j m=3*iterar h n+iterar h n%3 → s+1<peso j m) := by
  obtain ⟨f,g,h,w⟩ := cita base tr
  dsimp only
  rw [g,show (3*u+2)%3=2 by omega]
  refine ⟨?_,⟨p,mn,h,w⟩,fun m j => uno an tam tr l,fun m j => alto_derecho (by omega) tr⟩
  intro i c a
  have x := mantiene a (t+s+1-i)
  rw [← sumar,Nat.add_sub_of_le (by omega : i≤t+s+1),f] at x
  exact sin_antes an (alto tam l tr).1 x

end SocioTardio
#print axioms SocioTardio.minimo
#print axioms SocioTardio.primera
