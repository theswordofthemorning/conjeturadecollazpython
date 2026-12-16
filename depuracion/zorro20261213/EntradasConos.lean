/- El número de enteros que visitan una raíz aperiódica disminuye
   estrictamente al pasar a cada antepasada de la desigualdad. -/
import ConosEscalas
namespace IndiceOnce.Conos
open Salidas Copa
set_option maxHeartbeats 1200000

def Libre (a : Nat) : Prop := ∀ i, 0<i → iterar i a ≠ a
def Raiz (a : Nat) : Prop := 0<a ∧ a%3=2 ∧ Libre a
def Hija (a : Nat) : Nat :=
  if a%9=2 then (4*a-2)/3 else if a%9=8 then (2*a-1)/3 else 4*a
def Activa (a : Nat) : Nat := if a%9=5 then 0 else 1

theorem anterior {a b i : Nat} (h : Libre a) (e : iterar i b=a) : Libre b := by
  intro j hj t
  apply h j hj
  calc
    iterar j a = iterar (i+j) b := by rw [sumar,e]
    _ = a := by rw [Nat.add_comm,sumar,t,e]

theorem no_regresa {a b i : Nat} (h : Libre a) (e : iterar i b=a)
    (p : 0<i) : ¬ Visita a b := by
  rintro ⟨j,t⟩
  exact h (j+i) (by omega) (by rw [sumar,t,e])

theorem doble (a : Nat) : iterar 2 (4*a)=a := by
  rw [show 4*a=2^2*a by rfl, dobles]

theorem pasos {a : Nat} (h : Raiz a) (u : a%9≠5) :
    Hija a < 2*a ∧ ((a%9=2 ∧ T (Hija a)=(2*a-1)/3 ∧ T ((2*a-1)/3)=a) ∨
      (a%9=8 ∧ T (Hija a)=a)) := by
  obtain ⟨p,q,_⟩ := h
  unfold Hija
  split
  · exact ⟨by omega,Or.inl ⟨by omega,paso _ (by omega),paso _ (by omega)⟩⟩
  · split
    · exact ⟨by omega,Or.inr ⟨by omega,paso _ (by omega)⟩⟩
    · omega

theorem camino {a : Nat} (h : Raiz a) :
    ∃ i, 0<i ∧ i≤2 ∧ iterar i (Hija a)=a := by
  by_cases z : a%9=5
  · exact ⟨2,by decide,by decide,by rw [show Hija a=4*a by simp [Hija,z],doble]⟩
  rcases (pasos h z).2 with ⟨_,p,q⟩|⟨_,p⟩
  · exact ⟨2,by decide,by decide,by simpa [iterar,p] using q⟩
  exact ⟨1,by decide,by decide,by simpa [iterar] using p⟩

theorem hijas {a : Nat} (h : Raiz a) : Raiz (4*a) ∧ Raiz (Hija a) ∧ Hija a≤4*a := by
  obtain ⟨i,_,_,e⟩ := camino h
  obtain ⟨p,q,r⟩ := h
  refine ⟨⟨by omega,by omega,anterior r (doble a)⟩,
    ⟨?_,?_,anterior r e⟩,?_⟩ <;> unfold Hija <;> split <;> try omega
  all_goals split <;> omega

theorem disjuncion {a x : Nat} (h : Raiz a) (u : a%9≠5)
    (t : Visita x (4*a)) (v : Visita x (Hija a)) : False := by
  obtain ⟨i,p⟩ := t
  obtain ⟨j,q⟩ := v
  obtain ⟨d,g,l,e⟩ := camino h
  obtain ⟨o,r⟩ := pasos h u
  have b : iterar 1 (4*a)=2*a := by
    simpa [iterar] using (paso (x:=4*a) (2*a) (by omega))
  rcases Nat.le_total i j with t|t
  · by_cases a1 : j=i
    · rw [a1,p] at q; omega
    by_cases a2 : j=i+1
    · rw [a2,sumar,p,b] at q; omega
    have f : iterar (i+2) x=a := by rw [sumar,p,doble]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+2≤j by omega)
    rw [hk,sumar,f] at q
    exact no_regresa h.2.2 e g ⟨k,q⟩
  by_cases a1 : i=j
  · rw [a1,q] at p; omega
  by_cases a2 : i=j+1
  · have y := h.1
    rw [a2,sumar,q,iterar,iterar] at p
    rcases r with ⟨_,z,_⟩|⟨_,z⟩ <;> omega
  have f : iterar (j+d) x=a := by rw [sumar,q,e]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+d≤i by omega)
  rw [hk,sumar,f] at p
  exact no_regresa h.2.2 (doble a) (by decide) ⟨k,p⟩

open Classical in
noncomputable def Uno (p : Prop) := if p then 1 else 0

noncomputable def Cuenta (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Cuenta a n + Uno (Visita (n+1) a)

theorem aporte {a x : Nat} (h : Raiz a) :
    Uno (Visita x (4*a)) + Activa a * Uno (Visita x (Hija a)) + Uno (x=a) ≤
    Uno (Visita x a) := by
  classical
  obtain ⟨d,g,_,e⟩ := camino h
  have y : Visita x (4*a) → Visita x a := by
    rintro ⟨i,p⟩; exact ⟨i+2,by rw [sumar,p,doble]⟩
  have z : Visita x (Hija a) → Visita x a := by
    rintro ⟨i,p⟩; exact ⟨i+d,by rw [sumar,p,e]⟩
  by_cases b : x=a
  · subst x
    have w : Visita a a := ⟨0,rfl⟩
    simp [Uno,w,no_regresa h.2.2 (doble a) (by decide),no_regresa h.2.2 e g]
  by_cases j : Visita x (4*a)
  · by_cases t : a%9=5
    · simp [Uno,j,y j,b,Activa,t]
    have no : ¬Visita x (Hija a) := disjuncion h t j
    simp [Uno,j,y j,b,no]
  by_cases k : Visita x (Hija a)
  · by_cases t : a%9=5 <;> simp [Uno,b,j,z k,k,Activa,t]
  simp [Uno,j,k,b]

theorem recuento {a : Nat} (h : Raiz a) (n : Nat) :
    Cuenta (4*a) n + Activa a * Cuenta (Hija a) n + Uno (a≤n) ≤ Cuenta a n := by
  induction n with
  | zero =>
    have p := h.1
    simp [Cuenta,Uno,show ¬a≤0 by omega]
  | succ n ih =>
    have t := aporte (x:=n+1) h
    have v : Uno (a≤n+1)=Uno (a≤n)+Uno (n+1=a) := by
      unfold Uno
      repeat' first | split | omega
    rw [Cuenta,Cuenta,Cuenta,Nat.mul_add,v]
    omega

theorem baja {a n : Nat} (h : Raiz a) (p : a≤n) :
    Cuenta (4*a) n + Activa a * Cuenta (Hija a) n < Cuenta a n := by
  have c := recuento h n
  rw [show Uno (a≤n)=1 by simp [Uno,p]] at c
  exact c

theorem menor {a n : Nat} (h : Raiz a) (p : a≤n) :
    Cuenta (4*a) n < Cuenta a n ∧ Cuenta (Hija a) n < Cuenta a n := by
  have c := baja h p
  by_cases z : a%9=5
  · simp [Activa,z] at c
    simp [Hija,z,c]
  simp [Activa,z] at c
  omega

#print axioms pasos
#print axioms hijas
#print axioms disjuncion
#print axioms recuento
#print axioms baja
#print axioms menor
end IndiceOnce.Conos
