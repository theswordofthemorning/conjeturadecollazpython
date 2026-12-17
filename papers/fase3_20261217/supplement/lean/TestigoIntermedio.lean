/- Una trayectoria corta que alcance la marca siguiente desde
   debajo de su fuente impide dos flechas consecutivas. -/
import BloqueIntermedio
namespace TestigoIntermedio
open Salidas TechoTerminal EmparejarTecho EmparejarFuente FuenteTerminal
open MinimosTecho SaltoMinimo PrimeraMarca
variable {n k s t y x M i : Nat}

theorem anterior (f : Fuente k t) (g : 0<y) (u : y≤24*n+16) (b : y<t)
    (p : Primera (24*n+16) y k) : ¬Pierde (24*n+16) t := by
  obtain ⟨_,v,h,r⟩ := (DetectorTecho.exacto g u).mp p
  rw [unica h f] at r
  exact fun z => Nat.not_le.mpr b (z.1.2.2 y (.vuelta r))

theorem obliga (f : Fuente k t) (a : Fuente n s)
    (g : 0<y) (u : y≤24*n+16) (b : y<t)
    (p : Primera (24*n+16) y k)
    (q : Activa M s x) (r : Ruta M i x t) :
    ∃ z j, Activa M x z ∧ Ruta M j z t :=
  IntercalarPrecio.intermedia a q (anterior f g u b p) r

theorem evento (h : M<24*k+17) (w : iterar (i+2) y=27*k+20)
    (v : ∀ j, j<i → ∀ l, iterar (j+2) y=27*l+20 → 24*l+17≤M) :
    Primera M y k := by
  refine ⟨i,⟨h,?_⟩,?_⟩
  · rw [sumar i 2] at w
    exact w
  intro j u l a
  exact Nat.not_le.mpr a.1 (v j u l (by rw [sumar j 2]; exact a.2))

end TestigoIntermedio
#print axioms TestigoIntermedio.anterior
#print axioms TestigoIntermedio.obliga
#print axioms TestigoIntermedio.evento
