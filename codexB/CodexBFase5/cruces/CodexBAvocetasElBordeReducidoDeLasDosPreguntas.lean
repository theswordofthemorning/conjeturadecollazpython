import CodexBAvocetasElPrecioDeLaSeparacionEntreLosDosOrigenes

/- Codex B · R1622 · Avocetas. Para pasar de un tramo al cuadrado basta el borde reducido. Se conserva el término de separación en la condición individual. -/
namespace CodexBAvocetasElBordeReducidoDeLasDosPreguntas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo gana desde)
open CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde (minima esquina)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Cabe Mismas misma pasa)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo acuerdo alta)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja coeficiente primer_descenso equivalen)
open CodexBAvocetasDelCuadradoALosDosRelojesSinLimite (Total completo limita)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado Tramo finito amplia intervalo)
open CodexBAvocetasDosFraccionesConsecutivas (Par)
open CodexBAvocetasLosDosBordesEnUnaSolaLectura (cociente exacto exacto_sup)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra (valor inicial medio ultimo)

open CodexBAvocetasLosDosLadosDelSaltoEnTrescientosMilPasos (antes despues demora)
open CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen (prueba)
open CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos (Datos36 inicio siguiente final_del_censo todos largos)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil (cota)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (separa)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo valida_sup)
open CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva (traslada copias extremos)
open CodexBAvocetasElEncuentroQueInvierteLasDosPendientes (Vuelco orden firme siempre)
open CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo (evita exige_vuelco)
open CodexBAvocetasElPrecioDeLaSeparacionEntreLosDosOrigenes (paga resta precio)

def reducido (H : ℕ) := (coef H*(759*H+7500)-1)/5000

theorem necesario (h : Vuelco H n) :
    ∃a≤n,∃b≥n,5000*(b+coef H*(b-a))<coef H*(759*H+7500) := by
  obtain ⟨d,t,k,l,a,b,z,u,v,e,w⟩ := h
  have p : 0<coef H := (CodexBAvocetasCompararDosRelojesEnCualquierOrden.izquierda H).1
  exact ⟨a,u,b,v,(precio (u.trans v) z e p (separa l t w)).trans_le
    (Nat.mul_le_mul_left _ (by omega))⟩

theorem obliga (h : Vuelco H n) : n≤reducido H := by
  obtain ⟨a,_,b,v,w⟩ := necesario h
  unfold reducido
  omega

theorem cubre (t : reducido H<n) : Acuerdo H H n := evita fun h=>t.not_ge (obliga h)

theorem finita (t : ∀n,1<n → n≤reducido H → Acuerdo H H n) : Cuadrado H := by
  intro n p
  exact (le_or_gt n (reducido H)).elim (t n p) cubre

theorem salto (t : Tramo L) (a : reducido H≤L) : Cuadrado H :=
  finita fun n p l=>limita (t n p (l.trans a)) _ _

end CodexBAvocetasElBordeReducidoDeLasDosPreguntas
#print axioms CodexBAvocetasElBordeReducidoDeLasDosPreguntas.necesario
#print axioms CodexBAvocetasElBordeReducidoDeLasDosPreguntas.obliga
#print axioms CodexBAvocetasElBordeReducidoDeLasDosPreguntas.cubre
#print axioms CodexBAvocetasElBordeReducidoDeLasDosPreguntas.finita
#print axioms CodexBAvocetasElBordeReducidoDeLasDosPreguntas.salto
