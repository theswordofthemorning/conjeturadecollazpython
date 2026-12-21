import SaltoPar
import TresCimas
import Precio

/- Se dispone del vecino derecho del sitio X y la cota X<2x.
   El menor de la izquierda alcanza al origen si X acaba en la
   primera de las dos salidas. El derecho sirve en la otra. -/
namespace DosPar
open Salidas Reinicios IgualdadIdentitaria QuinceMenos
variable {x X y v d s q l u z r b : ℕ}

def dos (x d l y : ℕ) :=
  let X := iterar d x
  x<X ∧ X<2*x ∧ 0<y ∧ y<x ∧ iterar l y=3*X+2

theorem par (e : X=iterar d x) (a : x<X) (b : X<2*x) (h : X%2=0) :
    0<T X ∧ T X<x ∧ iterar (d+1) x=iterar 0 (T X) := by
  rw [sumar,←e]
  exact ⟨by rw [T,ite_eq_left h];omega,by rw [T,ite_eq_left h];omega,rfl⟩

theorem impar (e : X=iterar d x) (p : dos x d l y)
    (u' : X+1=2^(s+1)*u) (g : u%2=1) :
    let j := s+1
    let a := (X-1)/2
    (0<a ∧ a<x ∧ iterar (d+(j+2)) x=iterar (j+1) a) ∨
    (0<y ∧ y<x ∧ iterar (d+(j+2)) x=iterar (l+(j+2)) y) := by
  intro j a
  unfold dos at p
  dsimp only at p
  rw [←e] at p
  obtain ⟨h,b,hy,m,v⟩ := p
  rcases RelojPar.resuelve u' g v with f|f
  · have q : (X-1)%2=0 := by rw [pow_succ',mul_assoc] at u';omega
    have t : T (X-1)=a := by rw [T,ite_eq_left q]
    refine Or.inl ⟨by unfold a;omega,by unfold a;omega,?_⟩
    rw [sumar d (j+2),←e]
    exact f.2.trans (show iterar (j+2) (X-1)=iterar (j+1) a by rw [←t];rfl)
  · exact Or.inr ⟨hy,m,by rw [sumar d (j+2),←e];exact f.2⟩

theorem baja (p : dos x d l y) : Precio.Baja x := by
  let X := iterar d x
  obtain ⟨s,u,h,g⟩ := Cimas.quita (show X+1>0 by omega)
  cases s with
  | zero =>
    rw [pow_zero,one_mul] at h
    obtain ⟨a,b,c⟩ := par (X:=X) (d:=d) rfl p.1 p.2.1 (by omega)
    exact ⟨_,a,b,encuentro c⟩
  | succ s =>
    rcases impar (d:=d) rfl p h g with ⟨u',b,e⟩|⟨u',b,e⟩ <;> exact ⟨_,u',b,encuentro e⟩

def inicio (r t : ℕ) := r+589824*t
def asiste (z l d a : ℕ) := 2^l * 3^(peso d a+3-peso l z)

def prueba (a z d l : ℕ) : Bool :=
  decide (0<z ∧ z<a ∧ a < iterar d a ∧ iterar d a<2*a ∧
    2^d<3^peso d a ∧ 3^peso d a<2*2^d ∧
    iterar l z=3*iterar d a+2 ∧ peso l z ≤ peso d a+3 ∧
    asiste z l d a ≤ 2^d*9)

theorem conserva (h : prueba x z d l=true) (q : ℕ) :
    dos (x+2^d*(9*q)) d l (z+asiste z l d x*q) := by
  rw [prueba,decide_eq_true_eq] at h
  obtain ⟨a,b,c,m,k,t,i,g,f⟩ := h
  unfold dos
  dsimp only
  rw [(alzar d x _).1]
  refine ⟨Nat.add_lt_add_of_lt_of_le c (Nat.mul_le_mul_right _ k.le),
    ?_,by omega,?_,?_⟩
  · rw [mul_add,←mul_assoc 2 (2^d)]
    exact Nat.add_lt_add_of_lt_of_le m (Nat.mul_le_mul_right _ t.le)
  · rw [←mul_assoc _ 9]
    exact Nat.add_lt_add_of_lt_of_le b (Nat.mul_le_mul_right _ f)
  · rw [asiste,mul_assoc (2^l),(alzar l z _).1,i,
      ←mul_assoc (3^peso l z),←pow_add,Nat.add_sub_of_le g,pow_add 3]
    ring

theorem casilla (p : prueba (inicio r u) z (16+b) l=true) (q : ℕ) :
    dos (inicio r (u+2^b*q)) (16+b) l (z+asiste z l (16+b) (inicio r u)*q) := by
  rw [show inicio r (u+2^b*q)=inicio r u+2^(16+b)*(9*q) by rw [pow_add];unfold inicio;ring]
  exact conserva p q

#print axioms impar
#print axioms baja
#print axioms conserva
#print axioms casilla
end DosPar
