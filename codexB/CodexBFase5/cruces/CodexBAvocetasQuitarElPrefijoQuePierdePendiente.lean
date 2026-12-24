import CodexBAvocetasComoAcortarLaEsperaDeUnSocioReal

/- Codex B · R1604 · Avocetas. Quitar un prefijo de multiplicador menor que uno mejora estrictamente la pendiente de cualquier llegada que ya iguale o supere la del origen. -/
namespace CodexBAvocetasQuitarElPrefijoQuePierdePendiente
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasDosTestigosQueCierranElDiagrama (no_cero)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde separa largo grado)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo gana desde)
open CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde (minima esquina)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Cabe Mismas misma pasa)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo acuerdo alta anclas)
open CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen (copia encima corta)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosRivalesQuePuedenGanar (radio)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasCuantosRivalesExigeCompararPendientes (hasta)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja mejora coeficiente primer_descenso equivalen primero)
open CodexBAvocetasComoAcortarLaEsperaDeUnSocioReal (corta_real)

theorem desigualdad (l : 3^u<2^j) (h : 2^(j+r)*3^w≤2^d*3^(u+v)) :
    2^r*3^w<2^d*3^v := by
  rw [pow_add,pow_add,mul_assoc,mul_left_comm (2^d)] at h
  by_contra! t
  have a := Nat.mul_lt_mul_of_pos_right l (by positivity : 0<2^d*3^v)
  exact a.not_ge ((Nat.mul_le_mul_left _ t).trans h)

theorem corta (a : 3^peso j x<2^j) (l : j≤k) (e : iterar k x=iterar d n)
    (t : 2^k*3^peso d n≤2^d*3^peso k x) : ∃r<k,Mejor n d r := by
  have p : 0<j := by
    by_contra! u
    simp [show j=0 by omega,peso] at a
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [suma] at t
  exact ⟨r,by omega,iterar j x,by rw [←sumar,e],.inl (desigualdad a t)⟩

end CodexBAvocetasQuitarElPrefijoQuePierdePendiente
#print axioms CodexBAvocetasQuitarElPrefijoQuePierdePendiente.desigualdad
#print axioms CodexBAvocetasQuitarElPrefijoQuePierdePendiente.corta
