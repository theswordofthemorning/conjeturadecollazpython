import Mitad

/-!
  Forzar el signo ya elegido. En resto uno se lee ese bit.
  En resto dos se le anteponen las paridades 110.
-/
namespace TrasCorte
open Salidas SegundaVuelta

variable {n x y z s a b d u : ℕ}

def Signo (y s : ℕ) : Prop :=
  ∃ i, (∀ j<i, iterar j y%3=2) ∧ iterar i y%3=1 ∧ iterar i y%2=s

def A (z s : ℕ) := 3^s*9^z
def C (z s : ℕ) := 3^s*(5*z)+8^z*s
def previo (z : ℕ) := 3*z+1

theorem tres (hy : y%3=2) (he : 9*y+5=8*u) :
    iterar 3 y=u ∧ Alta y y 3 ∧ (∀ j<3, iterar j y%3=2) ∧ u%3=1 := by
  let a := (3*y+1)/2
  let b := (3*a+1)/2
  have ha : T y=a := paso a (by unfold a;omega)
  have hb : T a=b := paso b (by unfold b a;omega)
  have hc : T b=u := paso u (by unfold b a;omega)
  refine ⟨by simp only [iterar,ha,hb,hc],?_,?_,by omega⟩
  · intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with e|e|e|e <;>
      rw [e] <;> simp only [iterar,ha,hb,hc] <;> (try unfold b) <;> (try unfold a) <;> omega
  · intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with e|e|e <;>
      rw [e] <;> simp only [iterar,ha,hb] <;> (try unfold b) <;> (try unfold a) <;> omega

theorem inicial (hz : z=0 ∨ z=1) (hy : y%3=z+1)
    (he : 9^z*y+5*z=8^z*u) :
    iterar (3*z) y=u ∧ Alta y y (3*z) ∧
    (∀ j<3*z, iterar j y%3=2) ∧ u%3=1 := by
  rcases hz with rfl|rfl
  · simp only [pow_zero,one_mul,mul_zero,add_zero] at he
    refine ⟨he,?_,by omega,by omega⟩
    intro j hj
    rw [show j=0 by omega,iterar]
  · exact tres hy he

theorem uno (hs : s=0 ∨ s=1) (he : 3^s*y+s=2*x) :
    y%2=s ∧ T y=x := by
  rcases hs with rfl|rfl <;> simp only [pow_zero,pow_one,one_mul] at he <;>
    exact ⟨by omega,paso x (by omega)⟩

theorem anterior (hz : z=0 ∨ z=1) (hs : s=0 ∨ s=1)
    (hy : y%3=z+1) (he : A z s*y+C z s=2^(previo z)*x) :
    Signo y s ∧ iterar (previo z) y=x ∧
    (∀ n, n≤y → n≤x → Alta n y (previo z)) := by
  let u := (9^z*y+5*z)/8^z
  have hem : 9^z*y+5*z=8^z*u := by
    unfold u
    rcases hz with rfl|rfl <;> rcases hs with rfl|rfl <;>
      norm_num [A,C,previo] at * <;> omega
  obtain ⟨h,ha,hd,hr⟩ := inicial hz hy hem
  have hu : 3^s*u+s=2*x := by
    rcases hz with rfl|rfl <;> rcases hs with rfl|rfl <;>
      norm_num [A,C,previo] at he hem ⊢ <;> omega
  obtain ⟨hbit,hux⟩ := uno hs hu
  refine ⟨⟨3*z,hd,by rw [h];exact hr,by rw [h];exact hbit⟩,?_,?_⟩
  · rw [previo,sumar,h,iterar,iterar,hux]
  · intro n hny hnx
    apply (ha.menor hny).sigue h
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact le_trans hny (h ▸ ha (3*z) (by omega))
    · rw [iterar,iterar,hux]
      exact hnx

theorem preparar (hz : z=0 ∨ z=1) (hs : s=0 ∨ s=1)
    (hy : y%3=z+1) (he : A z s*y+C z s=2^(previo z+d)*x)
    (h : n≤y) (hx : n≤x) :
    Signo y s ∧ iterar (previo z+d) y=x ∧ Alta n y (previo z+d) := by
  rw [pow_add,mul_assoc] at he
  obtain ⟨a,b,c⟩ := anterior hz hs hy he
  obtain ⟨f,g⟩ := mitades d x
  have t : n≤2^d*x := le_trans hx (g 0 (by omega))
  exact ⟨a,by rw [sumar,b,f],(c n h t).sigue b (g.menor hx)⟩

#print axioms preparar
end TrasCorte
