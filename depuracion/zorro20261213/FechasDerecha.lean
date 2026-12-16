/- En la racha se exigen los plazos de una entrada nueva. Se pueden
   descartar también las primeras llegadas a 1 módulo tres. -/
import UmbralesRacha
import InduccionTresClases
namespace FechasDerecha
open Salidas TresUnos RachaDerecha EntradaRacha UmbralesRacha RaicesGrafo
open InduccionAisladas InduccionTresClases

def Racha (k s : Nat) := ∃ v, 81*k+21=2^s*v ∧ v%2=1

theorem existe (k : Nat) : ∃ s, Racha k s :=
  RachaVisitante.factor (by omega)

def Temprana (k H i : Nat) :=
    25≤H ∨ (i=1 ∧ k%2=1 ∧ ((23≤H ∧ k%4782969=3835215) ∨ (24≤H ∧ k%14348907=12692565)))

def Fecha (k H s i : Nat) :=
    i=0 ∨ s+2≤i ∨ (i≤s ∧ Temprana k H i ∧
      (1≤i → i+22≤H) ∧ (2≤i → i+28≤H) ∧ (3≤i → i+29≤H))

def LlegaEn (k H A i : Nat) := ∃ j, j≤H ∧ iterar j A=iterar i (81*k+20)

def Revisar (k H s : Nat) := ∃ A i, Sitio k A ∧ i≤H ∧ Fecha k H s i ∧
    iterar i (81*k+20)%3=2 ∧ LlegaEn k H A i

theorem dentro {k s i : Nat} (a : Racha k s) (p : i≤s) :
    ∃ v, 81*k+21=2^i*v := by
  obtain ⟨v,h,_⟩ := a
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 p) ⟨v,h⟩

theorem salida {k s : Nat} (a : Racha k s) : iterar (s+1) (81*k+20)%3=1 := by
  obtain ⟨v,h,r⟩ := a
  have y := Triangulo.racha s (81*k+20) v h
  have t : 3^s%2=1 := by rw [Nat.pow_mod]; simp
  have t1 : 3^s*v%2=1 := by rw [Nat.mul_mod,t,r]
  have t2 : 3^s*v%3=0 := by
    cases s with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at h ⊢; omega
    | succ s => rw [Nat.pow_succ',Nat.mul_assoc]; omega
  rw [sumar]
  change T (iterar s (81*k+20))%3=1
  unfold T; split <;> omega

theorem residuo {k H A i : Nat} (a : Sitio k A) (p : LlegaEn k H A i)
    (f : ∀ m, m<i → ¬LlegaEn k H A m) : iterar i (81*k+20)%3=2 := by
  obtain ⟨j,t,e⟩ := p
  cases i with
  | zero => change (81*k+20)%3=2; omega
  | succ i =>
    cases j with
    | zero =>
      rw [← e]
      change A%3=2
      rcases a with ⟨l,q,v⟩|⟨l,q,v⟩ <;> omega
    | succ j =>
      have x : iterar j A≠iterar i (81*k+20) :=
        fun c => f i (by omega) ⟨j,by omega,c⟩
      rw [sumar j 1,sumar i 1] at e
      rw [sumar i 1]
      change T (iterar j A)=T (iterar i (81*k+20)) at e
      change T (iterar i (81*k+20))%3=2
      unfold T at e ⊢
      split at e <;> split at e <;> split <;> omega

theorem fecha {k s H A i : Nat} (g : 0<k) (a : Racha k s) (w : Sitio k A)
    (p : LlegaEn k H A i) (f : ∀ m, m<i → ¬LlegaEn k H A m) :
    Fecha k H s i := by
  by_cases i0 : i=0
  · exact Or.inl i0
  by_cases o : s+2≤i
  · exact Or.inr (Or.inl o)
  have q : i≤s := by
    have u := residuo w p f
    have c : i≠s+1 := by intro e; rw [e,salida a] at u; contradiction
    omega
  obtain ⟨v,z⟩ := dentro a q
  obtain ⟨j,t,e⟩ := p
  have l : A<81*k+20 := by rcases w with ⟨l,h,c⟩|⟨l,h,c⟩ <;> omega
  have b := antes (y:=81*k+20) z l e
  have n : Nueva k A i (j-i) :=
    ⟨g,w,⟨v,z⟩,by rwa [show j-i+i=j by omega],
      fun m u r => f m u ⟨_,by omega,r⟩⟩
  obtain ⟨e1,e2,e3⟩ := plazos n
  refine Or.inr (Or.inr ⟨q,?_,by omega,by omega,by omega⟩)
  by_cases r : 25≤H
  · exact Or.inl r
  rcases (veinticuatro g w (by omega) z e).2 with x|⟨_,im,q⟩
  · exact False.elim (f 0 (by omega) ⟨j-i,by omega,x⟩)
  refine Or.inr ⟨by omega,im,?_⟩
  rcases q with ⟨y,u,a1,_⟩|⟨y,u,a1,_⟩
  · exact Or.inl ⟨by omega, by rw [a1,Nat.add_mul_mod_self_left]⟩
  exact Or.inr ⟨by omega, by rw [a1,Nat.add_mul_mod_self_left]⟩

theorem contactos {k H s : Nat} (g : 0<k) (a : Racha k s) :
    RaicesGrafo.Contacto H k (81*k+20) ∨ Directa k H ↔ Revisar k H s := by
  constructor
  · intro t
    have y : ∃ A i, Sitio k A ∧ i≤H ∧ LlegaEn k H A i := by
      rcases t with ⟨m,b,i,j,u,r,v,w,e⟩|⟨i,j,u,r,e⟩
      · refine ⟨b,i,?_,v,j,w,e.symm⟩
        rcases r with r|r
        · exact Or.inl ⟨m,by omega,r⟩
        exact Or.inr ⟨m,u,r⟩
      exact ⟨_,j,Or.inl ⟨k,Nat.le_refl _,rfl⟩,r,i,u,e⟩
    obtain ⟨A,i,x,v,h⟩ := y
    obtain ⟨m,l,r,f⟩ := minimo (P:=LlegaEn k H A) h
    exact ⟨A,m,x,by omega,fecha g a x r f,residuo x r f,r⟩
  rintro ⟨A,i,x,v,_,_,j,w,e⟩
  rcases x with ⟨l,u,rfl⟩|⟨l,u,rfl⟩
  · by_cases t : l=k
    · subst l; exact Or.inr ⟨j,i,w,v,e⟩
    exact Or.inl ⟨l,_,i,j,by omega,Or.inl rfl,v,w,e.symm⟩
  exact Or.inl ⟨l,_,i,j,u,Or.inr rfl,v,w,e.symm⟩

#print axioms existe
#print axioms salida
#print axioms residuo
#print axioms fecha
#print axioms contactos
end FechasDerecha
