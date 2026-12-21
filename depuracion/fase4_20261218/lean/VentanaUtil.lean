import UtilPar

/- En los sitios utilizables se obtiene la misma ventana para z.
   Los precios de la etiqueta siguen cubriendo la banda completa. -/
namespace RelojPar
open Salidas Reinicios
variable {a n y x z t D v R B h L : ℕ} {f : ℕ → ℚ} {s : ℚ}

theorem largo_util (p : protege a) (c : sitio a B L h z)
    (k : util a h (iterar L z)) : 2^16*3^B ≤ 2^L := by
  obtain ⟨q,d,r⟩ := c
  by_contra! l
  have m : 2^L*3^(peso 16 a+h) < 2^16*3^peso L z := by
    rw [d,show peso 16 a+B+h=B+(peso 16 a+h) by omega,pow_add (3:ℕ) B,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right l (by positivity)
  exact m.not_ge ((p _ _ _ q r k).2 (mira r m))

theorem desde_util (p : protege a) (c : sitio a B L h z)
    (k : util a h (iterar L z)) (i : ℕ) (e : i≤L) : a ≤ iterar i z := by
  have q : 0 < iterar i z := by
    have m := c.1
    clear e c k
    induction i generalizing z with
    | zero => exact m
    | succ i ih => exact ih (by unfold T; split <;> omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
  have b := c.2.2
  rw [sumar] at b k
  exact (p _ _ _ q b k).1

theorem ventana_util (ha : 3 ≤ a) (p : protege a)
    (r : 0<R) (e : etiqueta R a s f)
    (c : sitio a B L h z) (k : util a h (iterar L z))
    (d : z%2=1) : abre R a B L s z := by
  refine ⟨d,ventana r c ?_⟩
  have q := por_tramo e (fun i e => ha.trans (desde_util p c k i e))
  have b := e.2.2 _ _ c.2.2
  have g := e.1 z (ha.trans (desde_util p c k 0 (by omega)))
  linarith only [q,b,g]

theorem forzosa (ha : 3≤a) (hw : 11≤peso 16 a) (p : protege a)
    (r : 0<R) (e : etiqueta R a s f)
    (x' : x=origen a B v) (l : 2^n ∣ iterar 16 x+1)
    (m : y<x) (q : iterar D y=iterar (16+n) x) :
    ∃ t L h z, 0<t ∧ D=t+L+n ∧ sitio a B L h z ∧ util a h (iterar L z) ∧
        iterar t y=z+2^L*v ∧ 2^16*3^B ≤ 2^L ∧ a≤z ∧ abre R a B L s z ∧ h≤n := by
  obtain ⟨i,K,j,b,g,u,w,d,b',k,h'⟩ := extrae_util (by omega) hw p x' l m q
  exact ⟨i,K,j,b,g,u,w,k,b',largo_util p w k,desde_util p w k 0 (by omega),
      ventana_util ha p r e w k d,h'⟩

#print axioms largo_util
#print axioms desde_util
#print axioms ventana_util
#print axioms forzosa
end RelojPar
