/- Comprobación cerrada de ausencias en prefijos ordinarios, con poda
   por divisibilidad y por el máximo crecimiento del visitante. -/
import PlazoVecinas
namespace LimiteVecinas
open Salidas RachaDerecha InduccionAisladas RaicesGrafo

def inicio (k z : Nat) : Bool :=
  (z%9 == 2 && z ≤ 9*k+2) || (z%81 == 20 && z < 81*k+20)

def posible (k : Nat) : Nat → Nat → Bool
  | 0, z => inicio k z
  | h+1, z =>
    if z%3=0 ∨ 3^(h+1)*(81*k)≤2^(h+1)*(z+1) then false
    else inicio k z || posible k h (2*z) || (z%3 == 2 && posible k h ((2*z-1)/3))

theorem inicial {k A : Nat} (a : Sitio k A) : inicio k A = true := by
  simp [inicio]
  rcases a with ⟨l,_,_⟩|⟨l,_,_⟩ <;> omega

theorem tope {k A : Nat} (g : 0<k) (a : Sitio k A) {j H : Nat} (l : j≤H) :
    2^H*(iterar j A+1)<3^H*(81*k) := by
  induction H with
  | zero => have := BaseSalida.tamano g a; simp [show j=0 by omega,iterar]; omega
  | succ H ih =>
    by_cases d : j=H+1
    · subst j
      exact Nat.lt_of_le_of_lt (EntradaDirecta.cota _ _)
        (Nat.mul_lt_mul_of_pos_left (BaseSalida.tamano g a) (Nat.pow_pos (by decide)))
    have := ih (by omega)
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    omega

theorem buscar {k A : Nat} (g : 0<k) (a : Sitio k A) {j H : Nat} (l : j≤H) :
    posible k H (iterar j A)=true := by
  induction H generalizing j with
  | zero => rw [show j=0 by omega]; exact inicial a
  | succ H ih =>
    have p := PredecesorSalida.distinto a j
    have q := tope g a l
    rw [posible,if_neg (by omega),Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    cases j with
    | zero => exact Or.inl (Or.inl (inicial a))
    | succ j =>
      have w := ih (j:=j) (by omega)
      rw [sumar j 1]
      generalize iterar j A = z at w ⊢
      have e : iterar 1 z=T z := rfl
      rw [e]
      by_cases u : z%2=0
      · left; right; rwa [show 2*T z=z by unfold T; split <;> omega]
      right
      exact ⟨by unfold T; split <;> omega,by rwa [show (2*T z-1)/3=z by unfold T; split <;> omega]⟩

def pendiente (k H : Nat) : Bool := (List.range (H+1)).all fun i =>
    let z := iterar i (81*k+20)
    !(posible k H z) && 9*k+2 < 12*(z+1)

theorem excluir {k H : Nat} (g : 0<k) (p : pendiente k H=true) :
    ¬Apoyo k H (81*k+20) ∧ ¬Directa k H := by
  simp [pendiente,List.all_eq_true] at p
  have n (A i j : Nat) (a : Sitio k A) (r : i≤H) (s : j≤H)
      (e : iterar i (81*k+20)=iterar j A) : False := by
    have f := (p i (by omega)).1
    rw [e,buscar g a s] at f
    contradiction
  constructor
  · rintro (⟨m,b,i,j,l,w,r,s,e⟩|⟨i,r,_,h⟩)
    · apply n b i j _ r s e
      rcases w with w|w
      · exact Or.inl ⟨m,by omega,w⟩
      exact Or.inr ⟨m,l,w⟩
    have := (p i (by omega)).2
    omega
  rintro ⟨j,i,s,r,e⟩
  exact n _ i j (Or.inl ⟨k,by omega,rfl⟩) r s e.symm

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem uno : pendiente 7456540 27=true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem dos : pendiente 477218588 33=true := by decide +kernel

#print axioms buscar
#print axioms excluir
#print axioms uno
#print axioms dos
end LimiteVecinas
