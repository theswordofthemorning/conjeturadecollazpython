/- Dos impares entre cada par de entradas pares consecutivas en la lista
   de fechas pares. Equivalencia con la continuidad de flechas de coste uno. -/
import FlechaUnitaria
namespace CadenaUnitaria
open Salidas Copa TerminalesHuella VecinasPrefijo FuenteTerminal FlechaUnitaria

def Separada (x : Nat) :=
  ∀ i, iterar i x%2=0 → T (iterar i x)%4=3

def Tramo : Nat → Nat → Prop
  | 0,_ => True
  | k+1,s => ∃ t, Unidad s t ∧ Tramo k t

def Continua (s : Nat) := ∀ k, Tramo k s

variable {s t x F i j r v : Nat}

theorem cola (q : Separada x) (i : Nat) : Separada (iterar i x) := by
  intro j
  rw [← sumar]
  exact q _

theorem finRacha (f : FinImpar x F) (o : F%2=1) :
    ∃ r, iterar r x+1=F ∧ iterar r x%2=0 := by
  obtain ⟨n,v,h,_,rfl⟩ := f
  have := Triangulo.racha n x v h
  exact ⟨n,this,by omega⟩

theorem residuo (g : Separada x) (f : FinImpar x F) (o : F%2=1) : F%8=7 := by
  obtain ⟨n,y,u⟩ := finRacha f o
  have h := g n u
  unfold T at h
  split at h <;> omega

theorem terminal (g : Separada x) (y : x%4=3) (u : x%3=1) : Terminal x := by
  obtain ⟨F,f,o⟩ := VecinasPrefijo.existe x
  have := residuo g f o
  exact (clase (by omega)).mpr (Or.inr ⟨by omega,F,f,by omega⟩)

theorem proxima (g : Separada s) (b : 1<s) (t : Terminal s) :
    ∃ z, Unidad s z ∧ Separada z := by
  obtain ⟨n,h⟩ := corresponde (by omega) t (by omega)
  obtain ⟨i,y,u⟩ := finRacha (valor h).1 (by omega)
  have e : T (iterar i s)=18*n+13 := by unfold T; split <;> omega
  have j := cola g (i+1)
  rw [sumar i 1] at j
  change Separada (T (iterar i s)) at j
  have r := g i u
  rw [e] at j r
  exact ⟨_,⟨n,h,rfl,terminal j r (by omega)⟩,j⟩

theorem todos (g : Separada s) (b : 1<s) (t : Terminal s) : Continua s := by
  intro k
  induction k generalizing s with
  | zero => trivial
  | succ k ih =>
    obtain ⟨z,w,h⟩ := proxima g b t
    refine ⟨z,w,ih h ?_ ?_⟩
    · have := crece w; omega
    obtain ⟨_,_,_,v⟩ := w
    exact v

theorem hereda (g : Continua s) : ∃ t, Unidad s t ∧ Continua t := by
  obtain ⟨t,b,_⟩ := g 1
  refine ⟨t,b,?_⟩
  intro k
  obtain ⟨z,w,h⟩ := g (k+1)
  rwa [siguiente b w]

theorem previa (e : x+1=2^r*v) (u : i<r) : iterar i x%2=1 := by
  obtain ⟨j,q⟩ := Nat.exists_eq_add_of_le u
  rw [q,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at e
  have := Triangulo.racha _ _ _ e
  rw [Nat.mul_left_comm (3^i) 2] at this
  omega

theorem separada (g : Continua s) : Separada s := by
  intro i
  induction i using Nat.strongRecOn generalizing s with
  | ind i ih =>
    intro par
    obtain ⟨z,⟨n,f,rfl,t⟩,u⟩ := hereda g
    obtain ⟨r,v,b,o,h⟩ := (valor f).1
    have j := Triangulo.racha _ _ _ b
    have l : T (iterar r s)=18*n+13 := by unfold T; split <;> omega
    rcases Nat.lt_trichotomy i r with e|e|e
    · have := previa b e
      omega
    · have a := (clase (by omega)).mp t
      rw [e,l]
      rcases a with a|⟨a,_⟩ <;> omega
    obtain ⟨m,fm⟩ := Nat.exists_eq_add_of_le e
    rw [fm,sumar (r+1),sumar r 1] at par ⊢
    change iterar m (T (iterar r s))%2=0 at par
    change T (iterar m (T (iterar r s)))%4=3
    rw [l] at par ⊢
    exact ih m (by omega) u par

theorem equivalencia (b : 1<s) (t : Terminal s) : Continua s ↔ Separada s :=
  ⟨separada,fun g => todos g b t⟩

end CadenaUnitaria
#print axioms CadenaUnitaria.proxima
#print axioms CadenaUnitaria.todos
#print axioms CadenaUnitaria.separada
#print axioms CadenaUnitaria.equivalencia
