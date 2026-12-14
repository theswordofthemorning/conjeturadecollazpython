/- El visitante de J+1 pasos y una envolvente para los de hasta J pasos.
   La construcción del sitio y los recuentos se demuestran en UN_PASO_MAS.md. -/
import MapaFamilias
namespace UnPasoMas
open Salidas TresUnos MapaFamilias

theorem cinco (r k : Nat) :
    iterar 5 (familia r k) = iterar 5 r + 3^(peso 5 r + 1)*k := by
  rw [show familia r k = r + 2^5*(3*k) by unfold familia; omega,
      trasladar, Nat.pow_succ, Nat.mul_assoc]

theorem racha {l w v : Nat} (h : w + 1 = 2^l*v) :
    iterar l w + 1 = 3^l*v := by
  induction l generalizing w v with
  | zero => simpa [iterar] using h
  | succ l ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at h
    have ht : T w + 1 = 2^l*(3*v) := by
      rw [Nat.mul_left_comm]
      unfold T
      split <;> omega
    rw [iterar, ih ht, Nat.pow_succ, Nat.mul_assoc]

theorem visitante {l r k y v : Nat}
    (hy : y+1 = 3^l*v)
    (hw : iterar 5 r + 3^(peso 5 r+1)*k + 1 = 2^l*v) :
    iterar (5+l) (familia r k) = y := by
  rw [sumar,cinco]
  exact Nat.add_right_cancel ((racha hw).trans hy.symm)

theorem crecimiento (x j : Nat) :
    2^j * (iterar j x+1) ≤ 3^j * (x+1) := by
  induction j generalizing x with
  | zero => simp [iterar]
  | succ j ih =>
    have h : 2*(T x+1) ≤ 3*(x+1) := by unfold T; split <;> omega
    have h1 := Nat.mul_le_mul_left 2 (ih (T x))
    rw [iterar, Nat.pow_succ', Nat.mul_assoc, Nat.pow_succ 3, Nat.mul_assoc]
    apply Nat.le_trans h1
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ h

theorem hasta {x j d : Nat} (hj : j ≤ d) :
    2^d * (iterar j x + 1) ≤ 3^d * (x + 1) := by
  have hp : 2^(d-j) ≤ 3^(d-j) := Nat.pow_le_pow_left (by decide) _
  have h := Nat.mul_le_mul hp (crecimiento x j)
  rwa [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
    Nat.sub_add_cancel hj] at h

theorem despues_cinco {r k j d : Nat} (hj : j ≤ d) :
    2^d*(iterar (5+j) (familia r k)+1) ≤
      3^d*(iterar 5 r + 3^(peso 5 r + 1)*k + 1) := by
  rw [sumar,cinco]
  exact hasta hj

theorem bloque {y : Nat} (hy : y%3 = 2) :
    ∃ q x, (q=2 ∨ q=4 ∨ q=6) ∧ x%3=2 ∧ x%2=1 ∧ 3*x+1=2^(q+1)*y := by
  rcases (show y%9=2 ∨ y%9=5 ∨ y%9=8 by omega) with h|h|h
  · exact ⟨2,(8*y-1)/3,by omega⟩
  · exact ⟨4,(32*y-1)/3,by omega⟩
  · exact ⟨6,(128*y-1)/3,by omega⟩

theorem dirigir (n y : Nat) (hy : y%3=2) :
    ∃ b x, 3*n ≤ b ∧ b ≤ 7*n ∧ x%3=2 ∧
      ∀ k, iterar b (x+3*2^b*k) = y+3^(n+1)*k := by
  induction n generalizing y with
  | zero => exact ⟨0,y,by omega,by omega,hy,fun k => by simp [iterar]⟩
  | succ n ih =>
    obtain ⟨q,w,hq,hw,hp,he⟩ := bloque hy
    obtain ⟨b,x,h1,h2,h3,h4⟩ := ih w hw
    refine ⟨b+(q+1),x,by omega,by omega,h3,?_⟩
    intro k
    rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_assoc (3*2^b), sumar, h4, iterar]
    have hstep : T (w+3^(n+1)*(2^(q+1)*k)) = 2^q*(y+3^(n+1+1)*k) := by
      apply paso
      right
      rw [show 3^(n+1+1)=3*3^(n+1) from Nat.pow_succ', ← Nat.mul_assoc (3^(n+1)), Nat.mul_comm (3^(n+1)) (2^(q+1)),
        Nat.mul_assoc]
      rcases hq with h|h|h <;> subst q <;> simp only [Nat.mul_assoc] at * <;> omega
    rw [hstep,Copa.dobles]

end UnPasoMas
#print axioms UnPasoMas.dirigir
#print axioms UnPasoMas.visitante
#print axioms UnPasoMas.hasta
#print axioms UnPasoMas.despues_cinco
