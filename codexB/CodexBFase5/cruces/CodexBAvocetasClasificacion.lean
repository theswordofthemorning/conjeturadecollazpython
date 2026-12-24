import CodexBAvocetasElBorde

/- Codex B · R670 · Avocetas. En toda visita a uno se clasifican las reuniones hasta d más cuatro. Subir las dos parejas un factor nueve elimina incluso el único borde. -/
namespace CodexBAvocetasClasificacion
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasDosParejas
open CodexBAvocetasRelojesLibres (elige rechaza exacta)
open CodexBAvocetasElBorde (Borde si unica)
open CodexBDelCocienteAUnaFilaDeViajeros (dobles)
open CodexBElSaldoDeImparesAlLlegarAUno (par)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {x d h k : ℕ}

theorem clasifica (a : 0<x) (l : iterar d x=1) (k : ℕ) :
    Reunion x d k ↔ (peso d x+k)%2=0 ∨ Borde x d k := by
  constructor
  · intro t
    by_cases v : 2≤peso d x+k
    · exact Or.inl (((detector a ..).mp ((exacta a l v).mp t)).2)
    by_cases u : peso d x+k=1
    · exact Or.inr (unica a l u t)
    exact Or.inl (by omega)
  rintro (b|u)
  · exact reunion ((detector a ..).mpr ⟨l,b⟩)
  exact si u

theorem doble (a : 0<x) (l : iterar d x=1) :
    (Reunion x d 0 ∧ Reunion x d 1) ↔ ∃ j, x=2^j ∧ d=j+2 := by
  rw [clasifica a l,clasifica a l]
  unfold Borde
  constructor
  · rintro ⟨g,s⟩
    exact (g.resolve_left (by omega)).2
  rintro ⟨j,rfl,rfl⟩
  have f : iterar j (2^j)=1 ∧ peso j (2^j)=0 := by
    simpa only [CodexBTrazo.Trazo,mul_one] using dobles j 1
  exact ⟨Or.inr ⟨rfl,j,rfl,rfl⟩,
    Or.inl (by rw [Cota.sumaPeso,f.1,f.2,show peso 2 1=1 by decide +kernel])⟩

theorem sin_borde (a : 0<x) (l : iterar h x=1) (n k : ℕ) :
    Reunion x (h+2*n) (k+2) ↔ (peso h x+n+k)%2=0 := by
  have f : iterar (h+2*n) x=1 := by rw [sumar,l,(par n).1]
  rw [clasifica a f,Cota.sumaPeso,l,(par n).2,Borde]
  omega

theorem alternan (a : 0<x) (l : iterar h x=1) (n k : ℕ) :
    (Reunion x (h+2*n) (k+2) ↔ ¬Reunion x (h+2*n) (k+3)) ∧
    (Reunion x (h+2*n) (k+2) ↔ ¬Reunion x (h+2*(n+1)) (k+2)) ∧
    (Reunion x (h+2*n) (k+2) ↔ Reunion x (h+2*(n+2)) (k+2)) := by
  rw [show k+3=k+1+2 by omega]
  simp only [sin_borde a l]
  omega

end CodexBAvocetasClasificacion
#print axioms CodexBAvocetasClasificacion.clasifica
#print axioms CodexBAvocetasClasificacion.doble
#print axioms CodexBAvocetasClasificacion.sin_borde
#print axioms CodexBAvocetasClasificacion.alternan
