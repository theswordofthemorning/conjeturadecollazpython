/- Cierre por operaciones inversas. El límite M se aplica sólo al lado
   del visitante. Los puntos objetivo pueden ser mayores que M. -/
import CuarentaQuince
namespace InversaHuellas
open Salidas RaicesGrafo VecinasPrefijo HuellaPrefijo InduccionVecinas

def Inicio (b a : Nat) := b=a ∨ (b%3=2 ∧ 3*a+1=2*b) ∨
    (b=2*a+1 ∧ ∃ F, FinImpar a F ∧ F%4=3)

def Sube (b a : Nat) := a=2*b ∨ (b>1 ∧ b%3=1 ∧ 3*a+1=4*b) ∨
    (b%2=1 ∧ 2*a=3*b+1) ∨ (a=2*b+1 ∧ ∃ F, FinImpar b F ∧ F%4=3)

theorem ultimo {a b : Nat} : Ultima a b ↔ Inicio b a := by
  unfold Ultima Inicio
  apply or_congr Iff.rfl
  apply or_congr _ Iff.rfl
  unfold T
  split <;> omega

theorem mitad {b : Nat} :
    (∃ F, FinImpar (2*b+1) F ∧ F%4=1) ↔ (∃ F, FinImpar b F ∧ F%4=3) := by
  constructor
  · rintro ⟨_,⟨r,u,h,o,rfl⟩,z⟩
    cases r with
    | zero => omega
    | succ r =>
      rw [Nat.pow_succ',Nat.mul_assoc] at h z
      exact ⟨_,⟨r,u,by omega,o,rfl⟩,by omega⟩
  rintro ⟨_,⟨r,u,h,o,rfl⟩,z⟩
  exact ⟨_,⟨r+1,u,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,o,rfl⟩,
    by rw [Nat.pow_succ',Nat.mul_assoc]; omega⟩

theorem inversa {a b : Nat} (g : 0<b) : Baja a b ↔ Sube b a := by
  unfold Baja Sube
  apply or_congr (by omega)
  apply or_congr (by omega)
  apply or_congr (by omega)
  constructor
  · rintro ⟨_,_,_,p⟩
    have e : a=2*b+1 := by omega
    rw [e] at p
    exact ⟨e,mitad.mp p⟩
  rintro ⟨rfl,p⟩
  exact ⟨by omega,by omega,by omega,mitad.mpr p⟩

variable {M : Nat} {P U : Nat → Prop}

structure Cierre (M : Nat) (P U : Nat → Prop) : Prop where
  semillas : ∀ b a, P b → 0<a → a≤M → Inicio b a → U a
  pasos : ∀ b a, U b → 0<b → a≤M → Sube b a → U a

theorem contiene {z b : Nat} (c : Cierre M P U) (g : 0<z) (e : z≤M)
    (q : P b) (p : Desde z b) : U z := by
  obtain ⟨n,a,w,u⟩ := p
  induction w with
  | fin a => exact c.semillas b a q g e (ultimo.mp u)
  | @paso a x n y h _ ih =>
    obtain ⟨v,r,_⟩ := menor g h
    exact c.pasos x a (ih v (by omega) u) v e ((inversa v).mp h)

def Objetivo (k H b : Nat) := Huella H (9*k+2) b ∨ Huella H (81*k+20) b

theorem excluir {k H : Nat} (c : Cierre M (Objetivo k H) U)
    (prev : ∀ l, l<k → ∀ a, Lado l a → ∀ i, i≤H →
        0<iterar i a ∧ iterar i a≤M ∧ ¬U (iterar i a)) : Doble k H := by
  have paso : ∀ z, Lado k z → ¬Apoyada k H z := by
    rintro z s ⟨l,a,h,y,b,q,i,v,r⟩
    obtain ⟨g,e,n⟩ := prev l h a y i v
    apply n
    apply contiene c g e _ r
    rcases s with rfl|rfl
    · exact Or.inl q
    exact Or.inr q
  exact ⟨paso _ (Or.inl rfl),paso _ (Or.inr rfl)⟩

#print axioms ultimo
#print axioms mitad
#print axioms inversa
#print axioms contiene
#print axioms excluir
end InversaHuellas
