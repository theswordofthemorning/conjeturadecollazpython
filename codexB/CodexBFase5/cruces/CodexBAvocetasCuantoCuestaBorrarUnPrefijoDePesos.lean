import CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores

/- Codex B · R1286 · Avocetas. El mayor de los precios no puede estar en los pesos menores que w cuando el bloque añadido paga todas las divisiones anteriores. -/
namespace CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso elige sube limite)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil estreno)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Pendiente Reducida)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen inicio crece recorta_resto)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico domina umbral alcanza extremos)
open CodexBAvocetasElMaximoEnLaAlturaDelResto (escala)
open CodexBAvocetasElResponsableTambienEsPregunta (Record entra origen_maximo)
open CodexBAvocetasUnMaximoSinEmpates (unidad no_iguales)
open CodexBAvocetasUnFinalCortoParaElMaximo (potencia)
open CodexBAvocetasDeUnaColumnaBinariaATres (preimagen)
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas nuevas exacta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores (levanta muchos)

theorem techo (f : Firma d i w y) (v : u≤w) : nivel d y u≤3^u*2^(d-u) :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (cota f v).1 d))

theorem antes (r : u<w) (v : w≤d) : 3^u*2^(d-u)<3^w*2^(d-w) := by
  have a : 2^(w-u)<3^(w-u) := Nat.pow_lt_pow_left (by decide) (by omega)
  have t := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right a
    (by positivity : 0<2^(d-w))) (by positivity : 0<3^u)
  rw [←mul_assoc (3^u) (3^_),←pow_add 3,Nat.add_sub_of_le r.le,←pow_add 2,
    show w-u+(d-w)=d-u by omega] at t
  exact t

theorem piso (_f : Firma d i w y) : 3^w≤pico d w y :=
  le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0<2^(d-altura y w)))
    (domina (d:=d) (y:=y) (u:=w) le_rfl)

theorem minimo (f : Firma (d+r) i (w+r) y) (a : 2^(d-w+r)≤3^r)
    (l : u≤w+r) (h : pico (d+r) (w+r) y=nivel (d+r) y u) : w≤u := by
  by_contra! p
  have v := CodexBAvocetasLaFirmaDelSufijo.ancho f
  have t := (techo f l).trans_lt (antes p (by omega : w≤d+r))
  have b := Nat.mul_le_mul_left (3^w) a
  rw [←pow_add 3,show d-w+r=d+r-w by omega] at b
  have e := piso f
  rw [h] at e
  exact t.not_ge (b.trans e)

end CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos
#print axioms CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos.techo
#print axioms CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos.antes
#print axioms CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos.piso
#print axioms CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos.minimo
