import CodexBAvocetasElArbolDeLosIndicesElegidos

/- Codex B · R1337 · Avocetas. Un rival con menos impares debe partir más arriba en toda copia trasladada de un récord. -/
namespace CodexBAvocetasLaVentajaDeUnPesoMenor
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva estreno)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa sube divide corta)
open CodexBAvocetasElPesoDeUnAntecesorInterior (tope)
open CodexBAvocetasLosCocientesDeLasCuatroRamas (partes)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen inicio)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico domina umbral extremos)
open CodexBAvocetasElMaximoEnLaAlturaDelResto (estreno_resto)
open CodexBAvocetasElResponsableTambienEsPregunta (Record)
open CodexBAvocetasUnMaximoSinEmpates (unidad no_iguales)
open CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos (piso)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasGanarPorLaPendiente (Domina gana producto nivel_bajo)
open CodexBAvocetasElMismoRecordEnTodasLasCopias (favorece obliga criterio principal baja_indice)
open CodexBAvocetasTodoPrefijoDeUnRecord (antes prefijo firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida abajo arriba modulo test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz arbol caracteriza)

theorem estricto (l : u<w) (a : 3^u*2^m≤3^w) : 2^m<3^(w-u) := by
  have b : 2^m≤3^(w-u) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^u)
    rwa [←pow_add,Nat.add_sub_of_le l.le]
  refine lt_of_le_of_ne b ?_
  intro t
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w-u≠0)
  rw [e,pow_succ'] at t
  exact unidad m (Nat.mod_eq_zero_of_dvd ⟨_,t⟩)

theorem bajo (f : Firma d i w y) (l : k≤d) (a : 3^u*2^(d-k)≤3^w) :
    i/2^k≤y/3^u := by
  have h : 3^u*2^(d-k)*i≤2^d*y := by
    rw [valor f]
    exact (Nat.mul_le_mul_right _ a).trans (Nat.le_add_right ..)
  have b : 3^u*i≤2^k*y := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^(d-k))
    rwa [←mul_assoc,←mul_assoc,←pow_add,Nat.sub_add_cancel l,mul_comm (2^(d-k))]
  apply (Nat.le_div_iff_mul_le (by positivity : 0<3^u)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^k)
  have c := (Nat.mul_le_mul_left (3^u) (Nat.mul_div_le i (2^k))).trans b
  rwa [mul_left_comm,mul_comm (3^u)] at c

theorem pierde (f : Firma d i w y) (r : Record d w y) (p : 0<b)
    (l : k≤d) (a : iterar k x=y+3^w*b) (t : peso k x<w) :
    i+2^d*b<x := by
  have h := (nivel_bajo f r l a).2
  have e := estricto t h
  have q := bajo f l h
  have m := (inversa rfl a).2
  rw [(partes t.le y b).2] at m
  have c := Nat.mul_lt_mul_of_pos_right e p
  suffices u : (i+2^d*b)/2^k<x/2^k from lt_of_not_ge fun v=>u.not_ge (Nat.div_le_div_right v)
  rw [show 2^d*b=2^k*(2^(d-k)*b) by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le l],
    Nat.add_mul_div_left _ _ (by positivity : 0<2^k)]
  omega

end CodexBAvocetasLaVentajaDeUnPesoMenor
#print axioms CodexBAvocetasLaVentajaDeUnPesoMenor.estricto
#print axioms CodexBAvocetasLaVentajaDeUnPesoMenor.bajo
#print axioms CodexBAvocetasLaVentajaDeUnPesoMenor.pierde
