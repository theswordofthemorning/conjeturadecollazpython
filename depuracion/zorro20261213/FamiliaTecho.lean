/- Una familia de terminales distintos bajo N cuyas activaciones
   superan 9^(k+1). Se deja a la vista la dependencia en k. -/
import MinimosTecho
namespace FamiliaTecho
open VecinasPrefijo TerminalesHuella TechoTerminal MinimosTecho
def origen (k i : Nat) := 2^(2*k+3)*(12*i+1)-1
def ancho (k : Nat) := 2^(2*k+3)*(12*k+12)
def techo (k : Nat) := 9^(k+1)
variable {k i j : Nat}

theorem masUno (k i : Nat) : origen k i + 1=2^(2*k+3)*(12*i+1) := by
  have := Nat.mul_pos (Nat.pow_pos (n:=2*k+3) (by decide : 0<2)) (by omega : 0<12*i+1)
  unfold origen
  omega

theorem claseDoce (k i : Nat) : origen k i%12=7 := by
  have a : 2^(2*k+3)%12=8 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2*(k+1)+3=2*k+3+2 by omega,Nat.pow_add,Nat.mul_mod,ih]
  have b : (origen k i + 1)%12=8 := by
    rw [masUno,Nat.mul_mod,a,show (12*i+1)%12=1 by omega]
  omega

theorem separa (k i : Nat) : Cerrada (techo k) (origen k i) := by
  let F := 3^(2*k+3)*(12*i+1)
  have a := claseDoce k i
  have q : 3^(2*k+3)=techo k*3 := by
    rw [show 2*k+3=2*(k+1)+1 by omega,Nat.pow_succ,Nat.pow_mul]
    rfl
  have u : F%4=3 := by
    have l : techo k%4=1 := by unfold techo; rw [Nat.pow_mod]; simp
    unfold F
    rw [q,Nat.mul_mod,show (12*i+1)%4=1 by omega,Nat.mul_mod (techo k),l]
  have b : FinImpar (origen k i) F := ⟨2*k+3,12*i+1,masUno k i,by omega,rfl⟩
  have h := (clase (by omega : 0<origen k i)).mpr (Or.inr ⟨Or.inr a,F,b,u⟩)
  apply (umbral h (by omega) b).mpr
  have c : 1<techo k := by
    unfold techo
    rw [Nat.pow_succ]
    have := Nat.pow_pos (n:=k) (by decide : 0<9)
    omega
  have g := Nat.le_mul_of_pos_right (3^(2*k+3)) (by omega : 0<12*i+1)
  unfold F
  omega

theorem acota (u : i≤k) : origen k i≤ancho k := by
  have := masUno k i
  have := Nat.mul_le_mul_left (2^(2*k+3)) (by omega : 12*i+1≤12*k+12)
  unfold ancho
  omega

theorem orden (u : i<j) (k : Nat) : origen k i<origen k j := by
  have := masUno k i
  have := masUno k j
  have := Nat.mul_lt_mul_of_pos_left (by omega : 12*i+1<12*j+1)
    (Nat.pow_pos (n:=2*k+3) (by decide : 0<2))
  omega

theorem distintos (a : ancho k≤techo k) :
    ∃ f : Nat → Nat, (∀ i, i≤k → f i≤ancho k ∧ Minimo (techo k) (f i)) ∧
      ∀ i j, i<j → j≤k → f i≠f j := by
  obtain ⟨e,h,v⟩ := inyeccion a
  refine ⟨fun i => e (origen k i),?_,?_⟩
  · intro i u
    obtain ⟨_,g,b,_⟩ := h _ (acota u) (separa _ _)
    exact ⟨Nat.le_trans g (acota u),b⟩
  intro i j u w d
  exact Nat.ne_of_lt (orden u k) (v _ _ (acota (by omega)) (acota w)
    (separa k i) (separa k j) d)

end FamiliaTecho
#print axioms FamiliaTecho.separa
#print axioms FamiliaTecho.distintos
