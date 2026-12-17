/- Una racha impar a partir de 14 módulo 27 que acaba en dos
   ceros da una fuente con entrada anterior a la marca inicial. -/
import VentanaFlecha
namespace RachaOculta
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal
variable {u n k r i l y : Nat}

def Racha (u r : Nat) := ∀ i, i<r → iterar i u%2=1

theorem avanzar (p : Racha u (r+1)) : u%2=1 ∧ Racha (T u) r :=
  ⟨p 0 (by omega),fun i g => p (i+1) (by omega)⟩

theorem final (p : Racha u r) (h : iterar r u=y) (v : y%2=0) :
    FinImpar u (y+1) := by
  induction r generalizing u with
  | zero =>
    change u=y at h
    exact ⟨0,y+1,by rw [h]; simp,by omega,by simp⟩
  | succ r ih =>
    obtain ⟨g,t⟩ := avanzar p
    exact conservar (ih t h) (by unfold T; split <;> omega)

theorem resto (p : Racha u r) (g : u%27=14 ∨ u%27=8 ∨ u%27=26) (v : i≤r) :
    iterar i u%27=14 ∨ iterar i u%27=8 ∨ iterar i u%27=26 := by
  induction i generalizing u r with
  | zero => exact g
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨o,t⟩ := avanzar p
      apply ih t _ (by omega)
      unfold T
      split <;> omega

theorem acotar (p : Racha u r) (b : 8≤r) : 6561*u≤256*iterar r u := by
  have cuenta (i : Nat) (v : i≤r) : PalabrasExcursion.cuenta i u=i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [BalanceImpares.anadir,p i v,ih (by omega)]
  have g := CapasPrefijos.multiplicador 8 u
  rw [cuenta 8 b] at g
  suffices h : iterar 8 u≤iterar r u by omega
  have crecer (i : Nat) (v : i≤r) (a : 8≤i) : iterar 8 u≤iterar i u := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases q : i+1=8
      · rw [q]; exact Nat.le_refl _
      have := ih (by omega) (by omega)
      have := p i v
      rw [sumar i 1]
      change _≤T (iterar i u)
      unfold T
      split <;> omega
  exact crecer _ (Nat.le_refl _) b

theorem fuente (p : Racha u r) (b : 8≤r) (g : u=54*l+41)
    (e : iterar r u=4*(27*k+20)) : Fuente k (18*l+13) := by
  have m := p 0 (by omega)
  have t := p 1 (by omega)
  change u%2=1 at m
  change T u%2=1 at t
  have f : 2*T u=3*u+1 := by unfold T; split <;> omega
  have a : FinImpar (18*l+13) (36*k+27) := by
    obtain ⟨j,v,w,d,o⟩ := final p e (by omega)
    have c : v%3=0 := TerminalesHuella.tres (n:=j) (by omega)
    obtain ⟨s,h⟩ : ∃ s, v=3*s := ⟨v/3,by omega⟩
    rw [h,Nat.mul_left_comm] at w o
    exact ⟨j,s,by omega,by omega,by omega⟩
  exact IntercalarPrecio.porValor
    ((clase (by omega)).mpr (Or.inr ⟨by omega,_,a,by omega⟩)) a

end RachaOculta
#print axioms RachaOculta.final
#print axioms RachaOculta.resto
#print axioms RachaOculta.acotar
#print axioms RachaOculta.fuente
