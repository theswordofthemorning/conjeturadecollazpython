/- Estado común después de quince pasos y única salida anterior
   por corte o extremo de un índice menor. -/
import FiltroPeso
namespace ClasePeso
open Salidas TresUnos EntradaDirecta FiltroPeso ContinuarFiltroTres InduccionVecinas

def k (a : Nat) := 30805+32768*a
def x (a : Nat) := 9*k a+2
def y (a : Nat) := 81*k a+20
def z (a : Nat) := 499610+531441*a

theorem quince (a : Nat) : iterar 15 (x a)=z a ∧ iterar 15 (y a)=z a ∧
    peso 15 (x a)=10 ∧ peso 15 (y a)=8 ∧ z a%81=2 := by
  have f : iterar 15 (x 0)=499610 ∧ iterar 15 (y 0)=499610 ∧
      peso 15 (x 0)=10 ∧ peso 15 (y 0)=8 := by decide +kernel
  rw [show x a=x 0+2^15*(9*a) by unfold x k; omega,
      show y a=y 0+2^15*(81*a) by unfold y k; omega, trasladar,trasladar,
      pesoTrasladado,pesoTrasladado,f.1,f.2.1,f.2.2.1,f.2.2.2]
  unfold z
  omega

theorem conserva {i J n : Nat} (h : i≤J) (t : Nat) :
    peso i (n+2^J*(81*t))=peso i n ∧
    iterar i (n+2^J*(81*t))%81=iterar i n%81 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add,Nat.mul_assoc,pesoTrasladado,trasladar,Nat.mul_left_comm (2^u) 81,
    Nat.mul_left_comm (3^_) 81,Nat.add_mul_mod_self_left]
  exact ⟨rfl,rfl⟩

def Marca (e i n : Nat) := Prueba i (peso i n+e) (iterar i n%81)
instance (e i n : Nat) : Decidable (Marca e i n) := by
  unfold Marca Prueba
  infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem tabla : ∀ a ∈ List.range 9, ∀ i ∈ List.range 15,
    (Marca 0 i (x a) ↔ a=5 ∧ i=0) ∧ ¬Marca 2 i (y a) := by decide +kernel

theorem antes {a i : Nat} (l : i<15) :
    (Marca 0 i (x a) ↔ a%9=5 ∧ i=0) ∧ ¬Marca 2 i (y a) := by
  have w := tabla (a%9) (List.mem_range.mpr (by omega)) i (List.mem_range.mpr l)
  have u : x a=x (a%9)+2^15*(81*(a/9)) := by unfold x k; omega
  have v : y a=y (a%9)+2^15*(81*(9*(a/9))) := by unfold y k; omega
  have r := conserva (n:=x (a%9)) (J:=15) (i:=i) (by omega) (a/9)
  have s := conserva (n:=y (a%9)) (J:=15) (i:=i) (by omega) (9*(a/9))
  unfold Marca
  rw [u,v,r.1,r.2,s.1,s.2]
  exact w

def Comun (a j : Nat) := Prueba (15+j) (10+peso j (z a)) (iterar j (z a)%81)
def Hay (a J : Nat) := ∃ j, j≤J ∧ Comun a j

theorem despues (a j : Nat) :
    (Marca 0 (15+j) (x a) ↔ Comun a j) ∧ (Marca 2 (15+j) (y a) ↔ Comun a j) := by
  obtain ⟨u,v,s,t,_⟩ := quince a
  unfold Marca Comun
  rw [sumarPeso,sumarPeso,sumar,sumar,s,t,u,v,Nat.add_zero,
      show 8+peso j (z a)+2=10+peso j (z a) by omega]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem salida (a J : Nat) :
    (Simbolica 0 (x a) (15+J) ↔ a%9=5 ∨ Hay a J) ∧
    (Simbolica 2 (y a) (15+J) ↔ Hay a J) := by
  constructor
  · constructor
    · rintro ⟨i,h,p⟩
      by_cases q : i<15
      · exact Or.inl (((antes (a:=a) q).1.mp p).1)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 15≤i by omega)
      exact Or.inr ⟨j,by omega,(despues a j).1.mp p⟩
    rintro (r|⟨j,h,p⟩)
    · exact ⟨0,by omega,(antes (by decide : 0<15)).1.mpr ⟨r,rfl⟩⟩
    exact ⟨15+j,by omega,(despues a j).1.mpr p⟩
  constructor
  · rintro ⟨i,h,p⟩
    have q : 15≤i := Nat.le_of_not_lt (fun z => (antes (a:=a) z).2 p)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le q
    exact ⟨j,by omega,(despues a j).2.mp p⟩
  rintro ⟨j,h,p⟩
  exact ⟨15+j,by omega,(despues a j).2.mpr p⟩

theorem real {a J : Nat} (g : 1048576≤k a) (h : J≤385) :
    (Real (k a) (x a) (15+J) ↔ a%9=5 ∨ Hay a J) ∧
    (Real (k a) (y a) (15+J) ↔ Hay a J) := by
  have x0 : Tipo (k a) (x a) 0 := Or.inl ⟨rfl,rfl⟩
  have y0 : Tipo (k a) (y a) 2 := Or.inr ⟨rfl,rfl⟩
  rw [exacta g x0 (by omega),exacta g y0 (by omega)]
  exact salida a J

theorem comparte {a J : Nat} (t : Nat) : Hay (a+2^J*t) J ↔ Hay a J := by
  have c : ∀ i, i≤J → (Comun (a+2^J*t) i ↔ Comun a i) := by
    intro i l
    have d : z (a+2^J*t)=z a+2^J*(81*(6561*t)) := by
      unfold z
      rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_left_comm 531441 (2^J)]
      congr 2
      omega
    have u := conserva (n:=z a) l (6561*t)
    unfold Comun
    rw [d,u.1,u.2]
  constructor
  · rintro ⟨i,h,p⟩
    exact ⟨i,h,(c i h).mp p⟩
  rintro ⟨i,h,p⟩
  exact ⟨i,h,(c i h).mpr p⟩

#print axioms quince
#print axioms conserva
#print axioms tabla
#print axioms antes
#print axioms despues
#print axioms salida
#print axioms real
#print axioms comparte
end ClasePeso
