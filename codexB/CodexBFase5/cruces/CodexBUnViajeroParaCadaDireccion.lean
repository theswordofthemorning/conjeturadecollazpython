import CodexBElRecorridoConservaElCociente

/- Codex B · R561. La dirección da un origen impar explícito en la franja y el recorrido para cada prefijo. -/
namespace CodexBUnViajeroParaCadaDireccion
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente)
open CodexBElDestinoAltoRecuerdaAlBajo (nivel escala bajo escribe limite)
open CodexBLosPisosDelFrenteTernario (piso tabla forma altura)
open CodexBElFrenteAgotaLosPisos (sitio)
open CodexBDosMandosParaElFrente (boton gira sube_piso)
open CodexBReglasDeLaVueltaYElAscenso (mismo arriba divide unico impar)
open CodexBUnaSolaVueltaPorPiso (en_piso vueltas)
open CodexBCadaCandidataTieneOrigenUnico (centro normal pertenece_centro mismo_centro)
open CodexBDosOCuatroPosicionesPorEntrada (ancho hijo posicion)
open CodexBElPrecioDeLaDireccionEnElFrente (precio fecha cotas completa)
open CodexBUnTritoPorPisoYUnBitFinal (posicionT salto tipo tipo_bit legal paridad hijos)
open CodexBLaTablaCompletaDeDirecciones (unica)
open CodexBElCosteDeUnTritoEsUnoDosOCuatro (coste letra total)
open CodexBTrazo (Trazo junta)
open CodexBUnTritoEsUnCaminoReal (vert raiz retorna vivo abre ecuacion recorre)
open CodexBElItinerarioDeLosTritos (ruta trozos corto positivo camino salida)
open CodexBLaRecursionModularDeLaDireccion (eje bit regla)
open CodexBElMapaLeeElCaminoInverso (cancela coordenada cola semilla prepara direccion lee)
open CodexBMismosTritosMismaCelda (isometria recorte sitio_eje)
open CodexBElRecorridoConservaElCociente (division franja sufijo todas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def viajero (k y : ℕ) := raiz (retorna^[k] (semilla y))
def cifra (k y : ℕ) := viajero k y%2^precio (k+1) y

theorem extremo (h : b<2) (y : ℕ) : Trazo b 0 (2^b*y) y := by
  interval_cases b
  · simp [Trazo,iterar,peso]
  · simp only [Trazo,iterar,peso,T,pow_one];split <;> omega

theorem fecha_exacta (p : y∈piso (k+1)) :
    precio (k+1) y=1+coste k (ruta k (semilla y))+cola y := by
  have r := total k (ruta k (semilla y)) (prepara p).1
  rw [direccion p] at r
  exact r

theorem exacto (p : y∈piso (k+1)) :
    Trazo (precio (k+1) y) (k+1) (viajero k y) y := by
  obtain ⟨h,q,e⟩ := prepara p
  have t := salida k q
  rw [e] at t
  rw [fecha_exacta p]
  have c := junta t (extremo h y)
  exact c

theorem entrada (p : y∈piso (k+1)) :
    viajero k y%2=1 ∧ 2*2^precio (k+1) y≤viajero k y ∧
      viajero k y<3*2^precio (k+1) y := by
  refine ⟨?_,(franja (exacto p) p).2⟩
  have r := positivo k (prepara p).2.1
  unfold viajero raiz
  omega

theorem lugar (p : y∈piso (k+1)) :
    cifra k y<2^precio (k+1) y ∧ cifra k y%2=1 ∧
    cabecera (precio (k+1) y) (cifra k y)=viajero k y ∧
    punto (precio (k+1) y) (cifra k y)=y := by
  have t := sufijo (exacto p) p
  have a : cabecera (precio (k+1) y) (cifra k y)=viajero k y := t.1
  refine ⟨Nat.mod_lt _ (by positivity),?_,t⟩
  have h := (entrada p).1
  unfold cabecera at a
  omega

theorem simultaneo (p : y∈piso (k+1)) (a : ℕ) :
    Trazo (precio (k+1) y) (k+1) (a*2^precio (k+1) y+cifra k y)
      (a*3^(k+1)+y%3^(k+1)) := todas (exacto p) a

end CodexBUnViajeroParaCadaDireccion
#print axioms CodexBUnViajeroParaCadaDireccion.extremo
#print axioms CodexBUnViajeroParaCadaDireccion.fecha_exacta
#print axioms CodexBUnViajeroParaCadaDireccion.exacto
#print axioms CodexBUnViajeroParaCadaDireccion.entrada
#print axioms CodexBUnViajeroParaCadaDireccion.lugar
#print axioms CodexBUnViajeroParaCadaDireccion.simultaneo
