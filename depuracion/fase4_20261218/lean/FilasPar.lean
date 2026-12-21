import UnirCuentas

/- Para ejecutar la definición en el núcleo se guarda cada nivel de las
   primeras 52 bifurcaciones en una lista. Fuera de la lista se usa la
   misma función. La identidad memoria_eq no presupone ningún índice. -/
namespace EnlacePar
open Letras CifrasVuelta

def memoria (f : ℕ → Letras.Vector) (i : ℕ) : Letras.Vector :=
  ((List.range 92).map f).getD i (f i)

theorem memoria_eq (f : ℕ → Letras.Vector) (i : ℕ) : memoria f i = f i := by
  by_cases h : i < 92
  · have a : i < ((List.range 92).map f).length := by simpa using h
    simp [memoria,List.getD,List.getElem?_eq_getElem a]
  · have a : ((List.range 92).map f).length ≤ i := by simp;omega
    simp [memoria,List.getD,List.getElem?_eq_none a]

def capa : ℕ → ℕ → Letras.Vector
  | 0 => fun i => if i = 1 then nada else recortar (fondo 321)
  | n+1 => memoria (fun i => if i = 1 then nada else
      volver (67-n) (capa n (siguiente i false)) (capa n (siguiente i true)))

theorem capas {n : ℕ} (hn : n ≤ 52) (i : ℕ) :
    representa (321+n) i (capa n i) := by
  induction n generalizing i with
  | zero =>
    by_cases e : i=1
    · subst i
      simpa only [capa,↓reduceIte] using vacia 321
    · simpa only [capa,e,↓reduceIte] using hasta (sin_vecino (n:=321) le_rfl e)
  | succ n ih =>
    rw [capa,memoria_eq]
    by_cases e : i=1
    · subst i
      exact vacia _
    · simp only [e,↓reduceIte]
      have u : 67-n=388-(321+n) := by omega
      have v (b : Bool) : destino (388-(321+n)) i b = siguiente i b := by
        rw [destino,ite_eq_left (by omega)]
      rw [u]
      apply incorpora (n:=321+n) (by omega)
      · rw [v]
        exact ih (by omega) _
      · rw [v]
        exact ih (by omega) _

theorem completa {f : Ficha} (hw : f.w ≤ 16) (i : ℕ) :
    toma (capa 52 i) f = cuenta 373 i f :=
  (capas (n:=52) le_rfl i).2 f (by omega)

#print axioms memoria_eq
#print axioms capas
#print axioms completa
end EnlacePar
