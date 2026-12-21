import VentanaPar

/- La misma desigualdad local basta para todos los pasos. La verificación
   de las etiquetas y de la exclusión finita se mantiene separada. -/
namespace RelojPar
open Salidas
variable {R a z L h B n x v j D y : ℕ} {s : ℚ} {f : ℕ → ℚ}

def etiqueta (R a : ℕ) (s : ℚ) (f : ℕ → ℚ) :=
  (∀ i, 3 ≤ i → 0 ≤ f i) ∧
  (∀ i, 3 ≤ i → 3 ≤ T i → f i + precio R i ≤ f (T i)) ∧
  (∀ i k, banda k (iterar 16 a) i → f i ≤ s)

theorem por_tramo (p : etiqueta R a s f)
    (r : ∀ i ≤ n, 3 ≤ iterar i z) : f z+cobro R n z ≤ f (iterar n z) := by
  induction n generalizing z with
  | zero => simp [iterar,cobro]
  | succ n ih =>
    have u := p.2.1 z (r 0 (by omega)) (r 1 (by omega))
    have d := ih (z:=T z) (fun i e => r (i+1) (by omega))
    rw [iterar,cobro]
    linarith only [u,d]

theorem por_sitio (q : 3 ≤ a) (l : reserva a) (p : etiqueta R a s f)
    (c : sitio a B L h z) : cobro R L z ≤ s := by
  have d := por_tramo p (fun i e => q.trans (desde l c i e))
  have u := p.2.2 _ _ c.2.2
  have w := p.1 z (q.trans (desde l c 0 (by omega)))
  linarith only [w,d,u]

def abre (R a B L : ℕ) (s : ℚ) (z : ℕ) :=
  z%2=1 ∧ escala L B*(A a-ancho a R L s) ≤ (z:ℚ) ∧ (z:ℚ) < escala L B*A a

theorem ubica (q : 3 ≤ a) (l : reserva a) (r : 0 < R) (p : etiqueta R a s f)
    (c : sitio a B L h z) (g : z%2=1) : abre R a B L s z :=
  ⟨g,ventana r c (por_sitio q l p c)⟩

theorem aplaza (q : 3 ≤ a) (hw : 11 ≤ Reinicios.peso 16 a) (l : reserva a)
    (r : 0 < R) (p : etiqueta R a s f)
    (e : x=origen a B v) (d : 2^n ∣ iterar 16 x + 1)
    (m : y < x) (b : iterar D y = iterar (16+n) x)
    (vacio : ∀ i, 2^16*3^B ≤ 2^i → i < L →
      ∀ u, a ≤ u → abre R a B i s u → ∀ k, ¬ sitio a B i k u) :
    ∃ t i k u, 0 < t ∧ D=t+i+n ∧ L ≤ i ∧ sitio a B i k u ∧
      abre R a B i s u ∧ iterar t y=u+2^i*v := by
  obtain ⟨t,i,k,u,g,w,c,o,j',_,f'⟩ := necesario (by omega) hw l e d m b
  have h' := ubica q l r p c o
  refine ⟨t,i,k,u,g,w,?_,c,h',j'⟩
  by_contra! h
  exact vacio i f' h u (desde l c 0 (by omega)) h' k c

#print axioms por_sitio
#print axioms aplaza
end RelojPar
