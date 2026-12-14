import Std
/- El árbol se poda en cuanto la respuesta es constante.
   Un subárbol ternario recibe un peso uniforme de las tres ramas.
   La primera cifra de una unidad sólo admite dos ramas. -/
namespace Hojas

inductive Arbol where
  | hoja (acepta : Bool)
  | nodo (a b c : Arbol)

def sesgo : Arbol → Rat
  | .hoja true => -1
  | .hoja false => 1
  | .nodo a b c => (sesgo a + sesgo b + sesgo c) / 3

def interiores : Arbol → Rat
  | .hoja _ => 0
  | .nodo a b c => sesgo (.nodo a b c) + interiores a + interiores b + interiores c

def hojas : Arbol → Rat
  | .hoja true => -1
  | .hoja false => 1
  | .nodo a b c => hojas a + hojas b + hojas c

theorem rama (a : Arbol) : 2 * interiores a + sesgo a = hojas a := by
  induction a with
  | hoja acepta => cases acepta <;> simp [interiores, sesgo, hojas] <;> grind
  | nodo a b c ha hb hc =>
    simp only [interiores, sesgo, hojas]
    grind

def mixto (a b : Arbol) : Rat :=
  ((sesgo a + sesgo b)/2 + interiores a + interiores b)/2

theorem raiz (a b : Arbol) : 4 * mixto a b = hojas a + hojas b := by
  have ha := rama a
  have hb := rama b
  unfold mixto
  grind

#print axioms rama
#print axioms raiz
end Hojas
