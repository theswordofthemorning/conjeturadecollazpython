import CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos

/- Codex B · R1655 · Avocetas. Elevar una razón al cuadrado y multiplicarla por una razón pequeña permite mantener dos cotas con redondeo entero dirigido. -/
namespace CodexBAvocetasUnIntervaloParaUnaRazonDePotenciasEnormes
open CodexBAvocetasDosFraccionesConsecutivas (Par)
open CodexBAvocetasLosDosBordesEnUnaSolaLectura (cociente division exacto exacto_sup)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde)
open CodexBAvocetasElBordeReducidoDeLasDosPreguntas (reducido)
open CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen (cuota divisor tramo)
open CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos (borde_nuevo)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}

def Encierra (S x y : ℕ) (I : ℕ × ℕ) := I.1*y≤S*x ∧ S*x≤I.2*y

def paso (S a b : ℕ) (I : ℕ × ℕ) : ℕ × ℕ :=
  (I.1*I.1*a/(S*b),I.2*I.2*a/(S*b)+1)

theorem sube {I : ℕ × ℕ} (h : Encierra S x y I) (p : 0<S) (g : 0<b) (a : ℕ) :
    Encierra S (x*x*a) (y*y*b) (paso S a b I) := by
  have e : 0<S*b := Nat.mul_pos p g
  obtain ⟨u,v⟩ := h
  constructor
  · apply Nat.le_of_mul_le_mul_left _ p
    let l := (paso S a b I).1
    have f : l*(S*b)≤I.1*I.1*a := Nat.div_mul_le_self _ _
    calc
      _ = (l*(S*b))*(y*y) := by unfold l;ring
      _ ≤ (I.1*I.1*a)*(y*y) := Nat.mul_le_mul_right _ f
      _ = (I.1*y)*(I.1*y)*a := by ring
      _ ≤ (S*x)*(S*x)*a := Nat.mul_le_mul_right _ (Nat.mul_le_mul u u)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ p
  let w := (paso S a b I).2
  have f : I.2*I.2*a<w*(S*b) := (Nat.div_lt_iff_lt_mul e).mp (Nat.lt_succ_self _)
  calc
    _ = (S*x)*(S*x)*a := by ring
    _ ≤ (I.2*y)*(I.2*y)*a := Nat.mul_le_mul_right _ (Nat.mul_le_mul v v)
    _ = (I.2*I.2*a)*(y*y) := by ring
    _ ≤ (w*(S*b))*(y*y) := Nat.mul_le_mul_right _ f.le
    _ = _ := by unfold w;ring

theorem doble (x n : ℕ) : x^(n/2)*x^(n/2)*x^(n%2)=x^n := by
  rw [←pow_add,←pow_add,show n/2+n/2+n%2=n by omega]

end CodexBAvocetasUnIntervaloParaUnaRazonDePotenciasEnormes
#print axioms CodexBAvocetasUnIntervaloParaUnaRazonDePotenciasEnormes.sube
#print axioms CodexBAvocetasUnIntervaloParaUnaRazonDePotenciasEnormes.doble
