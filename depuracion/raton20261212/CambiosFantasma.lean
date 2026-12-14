/- El reloj de T sigue la paridad de órbitas no positivas, con cambios en los cortes. -/
import PrecioDeCortes
import FrecuenciaRama

namespace CambiosFantasma
open CadenaDeCortes Salidas TresUnos
open PuenteFases (F referencia)

def Sigue : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | l+1, x, g => x%2=g%2 ∧ Sigue l (T x) (F g)

theorem bloque {l x g : Nat} (hs : Sigue l x g) :
    3^peso l x*(x+g) = 2^l*(iterar l x + referencia l g) := by
  induction l generalizing x g with
  | zero => simp [peso,iterar,referencia]
  | succ l ih =>
    obtain ⟨hp,ht⟩ := hs
    have he : 3^(x%2)*(x+g) = 2*(T x+F g) := by
      unfold T F
      by_cases h : x%2=0
      · rw [if_pos h,if_pos (show g%2=0 by omega),h,Nat.pow_zero,Nat.one_mul]
        omega
      · rw [if_neg h,if_neg (show g%2≠0 by omega),show x%2=1 by omega,Nat.pow_one]
        omega
    rw [peso,Nat.pow_add,Nat.mul_assoc,he,Nat.mul_left_comm,ih ht,
      ← Nat.mul_assoc, ← Nat.pow_succ',iterar,referencia]

def Parcial (xs : List Termino) (t q x : Nat) (h : Int) :=
  Cadena xs t ∧ suma xs = (2:Int)^t*3^q*(x+h) ∧
  ∀ z ∈ xs, z.t≤t ∧ z.q≤t+q

theorem inicio (x q : Nat) : Parcial [] 0 q x (-(x:Int)) := by
  refine ⟨⟨⟨fun _ => rfl,by simp⟩,?_⟩,by rw [show (x:Int)+ -↑x = 0 by omega]; simp [suma],by simp⟩
  intro as z bs he
  have := congrArg List.length he
  simp at this

theorem agrupar (a b c d e f g : Int) (h : b*f=c*g) :
    a*(b*d)*e+a*(b*d)*(f-e)=a*c*d*g := by
  rw [← Int.mul_add,Int.add_comm e,Int.sub_add_cancel,Int.mul_assoc a (b*d),
    Int.mul_right_comm b d f,h,Int.mul_right_comm c g d,Int.mul_assoc a c,Int.mul_assoc]
  simp only [Int.mul_assoc]

theorem unir {xs : List Termino} {t q x g l : Nat} {h : Int}
    (hp : Parcial xs t (peso l x+q) x h) (hs : Sigue l x g) (hx : 0<x) :
    Parcial (xs++[⟨t,peso l x+q,(g:Int)-h⟩])
      (t+l) q (iterar l x) (referencia l g) := by
  let z : Termino := ⟨t,peso l x+q,(g:Int)-h⟩
  have he : suma (xs++[z]) =
      (2:Int)^(t+l)*3^q*((iterar l x:Int)+referencia l g) := by
    have h₁ := congrArg (fun m : Nat => (m:Int)) (bloque hs)
    simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at h₁
    have h₂ : (g:Int)-h=((x:Int)+g)-(x+h) := by omega
    have h₃ : suma (xs++[z]) = suma xs + valor z := by
      simp [suma]
    rw [h₃,hp.2.1]
    simp only [valor,z,Int.pow_add,h₂]
    exact agrupar _ _ _ _ _ _ _ h₁
  have hz : 0<iterar l x := by
    clear he hp hs z
    induction l generalizing x with
    | zero => exact hx
    | succ l ih =>
      rw [iterar]
      apply ih
      unfold T
      split <;> omega
  have hn : Enlace (xs++[z]) (t+l) := by
    refine ⟨by simp,fun _ => ?_⟩
    rw [he,Int.mul_assoc]
    refine ⟨Int.mul_ne_zero (Int.pow_ne_zero (by decide))
      (Int.mul_ne_zero (Int.pow_ne_zero (by decide)) (by omega)),Int.dvd_mul_right _ _⟩
  refine ⟨anadir (z:=z) hp.1 hn,he,?_⟩
  intro y hy
  have := PruebaM.peso_le l x
  rcases List.mem_append.mp hy with hu|hu
  · have := hp.2.2 y hu
    omega
  · simp at hu
    subst y
    simp only
    omega

#print axioms bloque
#print axioms unir
end CambiosFantasma
