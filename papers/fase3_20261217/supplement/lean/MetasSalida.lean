/- Criterio en el reloj del visitante. Para j≤24, fuera de la entrada
   inmediata, bastan dos valores por rama. -/
import RamasSalida
namespace MetasSalida
open Salidas RachaDerecha DosTrasRacha PredecesorSalida TablasSalida RamasSalida

def Meta (A i B d D E : Nat) :=
    (D≤d ∧ iterar d A+1=B) ∨ (E≤d ∧ 0<i ∧ iterar d A+2=3*B)

def Criterio (k A s F j : Nat) := Sitio k A ∧
    ((F%4=1 ∧ ∃ t i d, k=2*t+1 ∧ s=i+1 ∧ j=d+i+2 ∧ Meta A i (81*t+51) d 12 15) ∨
     (F%4=3 ∧ ∃ d, j=d+(s+1)+2 ∧ Meta A (s+1) (162*k+42) d 16 18))

theorem avanzar {A i B d D E v : Nat} (y : B=2^i*v) (q : Meta A i B d D E) :
    iterar i (iterar d A)+1=3^i*v := by
  rcases q with ⟨_,p⟩|⟨_,p,r⟩
  · exact Triangulo.racha _ _ _ (p.trans y)
  cases i with
  | zero => omega
  | succ i =>
    rw [abrir,Nat.pow_succ,Nat.mul_assoc]
    rw [Nat.pow_succ',Nat.mul_assoc] at y
    apply Triangulo.racha
    rw [Nat.mul_left_comm (2^i)]
    unfold T; split <;> omega

theorem vuelve {k s F j A : Nat} (e : Rama k s F) (c : Criterio k A s F j) :
    Otro k A s j := by
  rcases c with ⟨a,⟨b,t,i,d,rfl,rfl,rfl,m⟩|⟨b,d,rfl,m⟩⟩
  · obtain ⟨l,r,v,h,u,y,f,_⟩ := base_baja e (by omega)
    have : l=t := by omega
    subst l
    have : r=i := by omega
    subst r
    apply devolver e a
    rw [sumar,avanzar y m]
    exact Or.inl ⟨b,f.symm⟩
  obtain ⟨v,y,f,_⟩ := base_alta e
  apply devolver e a
  rw [sumar,avanzar y m]
  exact Or.inr ⟨b,f.symm⟩

theorem requiere {x i v : Nat} (p : iterar i x+1=3^i*v) :
    (x+2=3*(2^i*v) → 0<i) ∧ (x+4=9*(2^i*v) → 2≤i) := by
  cases i with
  | zero =>
    change x+1=1*v at p
    omega
  | succ i =>
    refine ⟨by omega,?_⟩
    cases i with
    | zero =>
      change T x+1=3*v at p
      unfold T at p; split at p <;> omega
    | succ i => omega

theorem equivale {k s F A j : Nat} (g : 0<k) (e : Rama k s F)
    (r : k%32≠19) (l : j≤24) : Otro k A s j ↔ Criterio k A s F j := by
  refine ⟨fun p => ⟨p.1,?_⟩,vuelve e⟩
  have u : 0<j := by
    cases j with
    | zero => exact False.elim (r (directo g e p).2.2.1)
    | succ j => omega
  rcases separar g e p u with ⟨b,t,i,v,d,w,m,kt,si,tj,y,x,z⟩|⟨b,d,w,m,tj,z⟩
  · refine Or.inl ⟨b,t,i,d,kt,si,tj,?_⟩
    have a := z.2.2.2.1
    have m := requiere x
    rw [← y] at m
    rcases bajos z (by omega) with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨h,m.1 (by omega),by omega⟩
    have := m.2 (by omega)
    exact False.elim (r ((tres_racha e).mpr ⟨by omega,b⟩))
  refine Or.inr ⟨b,d,tj,?_⟩
  have a := z.2.2.2.1
  rcases altos z (by omega) with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · exact Or.inl ⟨by omega,by omega⟩
  exact Or.inr ⟨h,by omega,by omega⟩

#print axioms vuelve
#print axioms equivale
end MetasSalida
