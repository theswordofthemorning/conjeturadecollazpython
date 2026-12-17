/- Terminales aislados en la zona superior del techo. Los once
   pasos iniciales permiten reservar cuatro pasos finales libres. -/
import DemoraDiadica
namespace AisladosDiadicos
open Salidas VecinasPrefijo TerminalesHuella TechoTerminal MinimosTecho
open PalabrasExcursion DemoraDiadica
variable {M x y a l : Nat}

def Aislado (M x : Nat) := 1<x ∧ x≤M ∧ ∀ y, Red M x y → x=y
def origen (a : Nat) := 6144*a+511
def punto (a : Nat) := 177147*a+14762

theorem aislar (g : Terminal x) (p : 3*M+1<4*x) (r : Red M a y) : a=x ↔ y=x := by
  induction r with
  | base => exact Iff.rfl
  | @baja z b u v d =>
    constructor
    · intro e; subst z; exact False.elim (g b d)
    intro e
    subst b
    unfold Baja at d
    omega
  | vuelta _ ih => exact ih.symm
  | unir _ _ ih ij => exact ih.trans ij

theorem terminal (a : Nat) : Terminal (origen a) := by
  unfold origen
  apply (clase (by omega)).mpr
  right
  exact ⟨by omega,3^9*(12*a+1),⟨9,12*a+1,by omega,by omega,rfl⟩,by omega⟩

theorem racha (a i : Nat) (b : i≤9) : origen a≤iterar i (origen a) := by
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le b
  have e : origen a+1=2^9*(12*a+1) := by unfold origen; omega
  rw [t,Nat.pow_add,Nat.mul_assoc] at e
  have o := Triangulo.racha _ _ _ e
  have := Nat.mul_le_mul_right (2^k*(12*a+1)) (Nat.pow_le_pow_left (by decide : 2≤3) i)
  omega

theorem once (a : Nat) :
    iterar 11 (origen a)=punto a ∧ Tarda 11 (origen a) ∧ 16*origen a<punto a := by
  have e : origen a+1=2^9*(12*a+1) := by unfold origen; omega
  have g := Triangulo.racha _ _ _ e
  have t : iterar 10 (origen a)=118098*a+9841 := by
    rw [show 10=9+1 by rfl,sumar]
    change T (iterar 9 (origen a))=_
    unfold T; split <;> omega
  have u : iterar 11 (origen a)=punto a := by
    rw [show 11=10+1 by rfl,sumar,t]
    change T (118098*a+9841)=_
    unfold T punto; split <;> omega
  refine ⟨u,?_,by unfold origen punto; omega⟩
  intro i b
  by_cases k : i≤9
  · exact racha a i k
  rcases (show i=10 ∨ i=11 by omega) with rfl|rfl
  · rw [t]; unfold origen; omega
  rw [u]; unfold origen punto; omega

theorem demora (p : Tarda l (punto a)) : Tarda (l+15) (origen a) := by
  obtain ⟨e,b,t⟩ := once a
  intro i u
  by_cases v : i≤11
  · exact b i v
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 11≤i)
  rw [sumar 11,e]
  by_cases g : j≤l
  · have := p j g; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : l≤j)
  rw [sumar]
  have w := CapasPrefijos.multiplicador k (iterar l (punto a))
  have y := Nat.le_mul_of_pos_left (iterar l (punto a))
    (Nat.pow_pos (n:=cuenta k (iterar l (punto a))) (by decide : 0<3))
  have f : 2^k≤16 := Nat.pow_le_pow_right (by decide : 0<2) (show k≤4 by omega)
  have := Nat.le_trans (p l (Nat.le_refl _))
    (Nat.le_trans y (Nat.le_trans w (Nat.mul_le_mul_right _ f)))
  omega

theorem familia (b : 2^(l+15)≤M) :
    Muchos (inferior l) (fun x => Aislado M x ∧ Tarda (l+15) x) := by
  let a := M/8192+1
  rw [Nat.pow_add] at b
  have r := muchos (punto a) 177147 l (by decide)
  refine imagen (f:=fun u => origen (a+u)) r ?_ ?_
  · rintro u ⟨v,p⟩
    have h : 3*M+1<4*origen (a+u) := by unfold origen a; omega
    refine ⟨⟨by unfold origen; omega,by unfold origen a; omega,?_⟩,?_⟩
    · intro y t
      exact ((aislar (terminal _) h t).mp rfl).symm
    apply demora
    rwa [show punto (a+u)=punto a+177147*u by unfold punto; omega]
  intro i j _ _ e
  unfold origen at e; omega

end AisladosDiadicos
#print axioms AisladosDiadicos.aislar
#print axioms AisladosDiadicos.once
#print axioms AisladosDiadicos.demora
#print axioms AisladosDiadicos.familia
