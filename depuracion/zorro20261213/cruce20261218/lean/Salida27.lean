import Tardio27
import Equilibrio

/-!
  Serie de reuniones en cualquier fila admitida de Victus 3.
  El criterio de signo reconoce exactamente la unión de la serie.
  El parámetro k y el socio son los mismos en los dos cálculos.
-/
namespace Citas
open Salidas Reinicios Tardio27 PrecioLateral BandaImpar
open Finset Filter Topology
open scoped Classical

variable {s t a u v k z : ℕ} {f : Fila}

theorem unico (p : Todo s a (4*u+2)) (q : Todo t a (4*v+2)) : s = t := by
  suffices ∀ i j b c, Todo i a (4*b+2) → Todo j a (4*c+2) → i ≤ j by
    exact le_antisymm (this _ _ _ _ p q) (this _ _ _ _ q p)
  intro i j b c hi hj
  by_contra! h
  obtain ⟨d,hd⟩ : ∃ d, i=j+(d+1) := ⟨i-j-1,by omega⟩
  unfold Todo at *
  rw [hd,pow_add 2 j,pow_add 3 j,mul_assoc,mul_right_comm (3^j) _ (a+1),←hj,mul_assoc] at hi
  have eq := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0<2) j) hi
  rw [pow_succ',mul_assoc] at eq
  have par := congrArg (·%2) eq
  rw [Nat.mul_mod (4*c+2+1),impar] at par
  omega

theorem conservar (p : Todo s a z) {i : ℕ} (h : Elige (3*z+2) i) :
    Elige (3*a+2) i := by
  induction s generalizing z with
  | zero =>
    have e := (BandaImpar.sigue p).1
    rw [iterar] at e
    exact e.symm ▸ h
  | succ s ih =>
    obtain ⟨b, hb, hf, hr⟩ : ∃ b, Todo s a b ∧ b%2=1 ∧ T b=z := by
      have par : z%3=2 := by
        have hu : (2^(s+1)*(z+1))%3=0 := by rw [p,pow_succ',mul_assoc]; omega
        have := RachaInversa.tres hu
        omega
      refine ⟨(2*z-1)/3,?_,by omega,?_⟩
      · apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
        have h' : 3*((2*z-1)/3+1) = 2*(z+1) := by omega
        rw [mul_left_comm 3 _ (_+1),h',←mul_assoc,←pow_succ,p,pow_succ',mul_assoc]
      · unfold T
        split <;> omega
    apply ih hb
    apply Elige.sigue _ _ (by omega)
    have e : T (3*b+2)=3*z+2 := by
      unfold T at hr ⊢
      split at hr <;> split <;> omega
    rwa [e]

theorem decide_fin (hz : z%2=0) :
    Elige (3*z+2) (((3*z+2)/2)%2) := by
  apply Elige.sigue _ _ (by omega)
  rw [T,ite_eq_left (show (3*z+2)%2=0 by omega)]
  exact Elige.decide _ (by omega)

theorem cuando : Elige (3*a+2) 0 ↔ ∃ s u, Todo s a (4*u+2) := by
  constructor
  · intro h
    obtain ⟨j,b,e,hb⟩ := Cimas.quita (x := a+1) (by omega)
    let c := 3^j*b-1
    have ho : 3^j*b%2=1 := by rw [Nat.mul_mod,impar,hb]
    have he : Todo j a c := by
      unfold Todo
      rw [show c+1=3^j*b by unfold c; omega,e,mul_left_comm]
    have hi := PrecioLateral.unico h (conservar he (decide_fin (by unfold c; omega)))
    exact ⟨j,c/4, by rwa [show 4*(c/4)+2=c by omega]⟩
  · rintro ⟨j,u,h⟩
    apply conservar h
    have e := decide_fin (z:=4*u+2) (by omega)
    rwa [show (3*(4*u+2)+2)/2%2=0 by omega] at e

def seleccion (f : Fila) (k : ℕ) := ∃ s u, Todo s (socio f k) (4*u+2)

theorem mitad (f : Fila) :
    Tendsto (fun N : ℕ => (#{k ∈ range N | seleccion f k}:ℝ) / N) atTop (𝓝 (1/2)) := by
  have h := Letras.mitad_exacta (s:=0) (x:=3*f.a+2) (c:=3^20) (by decide) (by omega)
    (by decide) (by decide)
  refine h.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  unfold Letras.cuenta
  have e (k : ℕ) : 3*f.a+2+3^20*k = 3*socio f k+2 := by unfold socio; omega
  congr 3
  ext i
  rw [mem_filter,mem_filter,e,cuando]
  rfl

#print axioms unico
#print axioms conservar
#print axioms decide_fin
#print axioms cuando
#print axioms mitad
end Citas
