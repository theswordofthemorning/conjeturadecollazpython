/- Una sola subprogresión para un número arbitrario de candidatos.
   Se conserva todo el prefijo ya elegido en los enlaces anteriores. -/
import FaseSiete
namespace Dirigir
open Salidas SieteRelojes

def Todos (x h C n B : Nat) :=
  ∃ L w, h≤L ∧ L≤B ∧ w<2^(L-h) ∧ ∀ z,
    let y := x+2^h*(C*(w+2^(L-h)*z))
    ∀ j, j≤n → iterar L y=iterar L (destino y j)

def cota : Nat → Nat → Nat
  | 0,h => h
  | n+1,h => 23*cota n h+100

theorem destino_cero (x : Nat) : destino x 0=x := by
  have := escala x 0
  omega

theorem desplazar (x j v : Nat) :
    destino (x+v) j=destino x j+9^j*v := by
  have ha := escala (x+v) j
  have hb := escala x j
  rw [show 4*(x+v)+1=4*x+1+4*v by omega,Nat.mul_add,Nat.mul_left_comm (9^j) 4] at ha
  omega

theorem agregar {x h C n B : Nat} (hc : C%2=1) (ht : Todos x h C n B) :
    Todos x h C (n+1) (23*B+100) := by
  obtain ⟨L,w,hh,hb,hw,he⟩ := ht
  let a := x+2^h*(C*w)
  have hp : (9^n*C)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,hc]; simp
  obtain ⟨k,u,hk,hu,hs⟩ := siete (A:=0) (x:=destino a n) (t:=destino a n+7)
    (by simp) hp L
  have hl : k≤22*L+100 := by unfold limite margen at hk; omega
  refine ⟨L+k,w+2^(L-h)*u,by omega,by omega,?_,?_⟩
  · have := Nat.mul_le_mul_left (2^(L-h)) (show u+1≤2^k by omega)
    rw [Nat.mul_succ] at this
    rw [show L+k-h=L-h+k by omega,Nat.pow_add]
    omega
  intro z
  let v := u+2^k*z
  let y := x+2^h*(C*(w+2^(L-h)*v))
  have hy : y=a+2^L*(C*v) := by
    unfold y a
    rw [Nat.mul_add C w,Nat.mul_add (2^h),
        Nat.mul_left_comm C (2^(L-h)),←Nat.mul_assoc (2^h) (2^(L-h)),←Nat.pow_add,
        show h+(L-h)=L by omega,Nat.add_assoc]
  have hj (j : Nat) (hg : j≤n) : iterar (L+k) y=iterar (L+k) (destino y j) := by
    rw [sumar,sumar L k (destino y j)]
    exact congrArg (iterar k) (he v j hg)
  dsimp only
  rw [show L+k-h=L-h+k by omega,Nat.pow_add,Nat.mul_assoc (2^(L-h)) (2^k),
    Nat.add_assoc w,←Nat.mul_add]
  intro j hg
  by_cases h0 : j≤n
  · exact hj j h0
  rw [show j=n+1 by omega]
  apply (hj n (Nat.le_refl _)).trans
  have hd : destino y n=destino a n+2^L*(9^n*C*v) := by
    rw [hy,desplazar,Nat.mul_left_comm (9^n) (2^L),Nat.mul_assoc (9^n)]
  rw [siguiente,hd]
  have hs' := hs z
  dsimp only at hs'
  rw [Nat.zero_add, siguiente, destino_cero] at hs'
  exact hs'

theorem todos (x h n C : Nat) (hc : C%2=1) : Todos x h C n (cota n h) := by
  induction n with
  | zero =>
    refine ⟨h,0,by omega,by simp [cota],Nat.two_pow_pos _,?_⟩
    intro z y j hj
    rw [show j=0 by omega,destino_cero]
  | succ n ih => exact agregar hc ih

#print axioms agregar
#print axioms todos
end Dirigir
