import FondoInverso

/- Las primeras 52 bifurcaciones conservan las rectas del vecino.
   El rastro ternario comienza vacío al entrar a la fecha 68. -/
namespace AlturaInversa
open Salidas Reinicios Letras EnlacePar

def primeros : ℕ → ℕ → Letras.Vector
  | 0 => fun i => if i=1 then nada else recortar (pesoFinal 321 inicio)
  | n+1 => memoria (fun i => if i=1 then nada else
      devuelve (67-n) inicio (primeros n (siguiente i false))
        (primeros n (siguiente i true)))

theorem puntos {n : ℕ} (hn : n≤52) (i : ℕ) :
    codifica (321+n) i inicio (primeros n i) := by
  induction n generalizing i with
  | zero =>
    by_cases e : i=1
    · subst i
      simpa only [primeros,↓reduceIte] using muerto_1 321 inicio
    · simpa only [primeros,e,↓reduceIte] using hasta_68 (ultimas (n:=321) le_rfl e inicio)
  | succ n ih =>
    rw [primeros,memoria_eq]
    by_cases e : i=1
    · subst i
      exact muerto_1 _ _
    · simp only [e,↓reduceIte]
      have u : 67-n=388-(321+n) := by omega
      have v (b : Bool) : destino (388-(321+n)) i b = siguiente i b := by
        rw [destino,ite_eq_left (by omega)]
      have t (b : Bool) : cambio (388-(321+n)) inicio b = inicio := by
        rw [cambio,ite_eq_left (by omega)]
      rw [u]
      apply rama (n:=321+n) (by omega) <;> rw [v,t] <;> exact ih (by omega) _

theorem valor_total {f : Ficha} (hw : f.w≤16) (i : ℕ) :
    CifrasVuelta.toma (primeros 52 i) f=finales 373 i inicio f :=
  (puntos (n:=52) le_rfl i).2 f (by omega)

#print axioms puntos
#print axioms valor_total
end AlturaInversa
