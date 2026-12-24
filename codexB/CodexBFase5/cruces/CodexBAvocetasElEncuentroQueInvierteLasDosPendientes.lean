import CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil

/- Codex B · R1619 · Avocetas. Un desacuerdo necesita una reunión en que el viajero de arriba tenga mayor pendiente y el de abajo no haya cruzado antes. -/
namespace CodexBAvocetasElEncuentroQueInvierteLasDosPendientes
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

def Vuelco (H n : ℕ) := ∃d≤H,∃k≤H,∃a b,
    Previa d a ∧ a≤n ∧ n≤b ∧ iterar k b=iterar d a ∧
      2^k*3^peso d a<2^d*3^peso k b

theorem orden (h : ¬Vuelco H n) (t : d≤H) (l : k≤H) (p : Previa d a)
    (u : a≤n) (v : n≤b) (e : iterar k b=iterar d a) :
    2^d*3^peso k b≤2^k*3^peso d a :=
  le_of_not_gt fun z=>h ⟨d,t,k,l,a,b,p,u,v,e,z⟩

theorem firme (h : ¬Vuelco H n) (t : d≤H) (p : Previa d a) (u : a≤n)
    (v : n≤ iterar d a) : 2^d≤3^peso d a := by
  have q := orden h t (Nat.zero_le H) p u v (by rw [iterar])
  simpa only [peso,pow_zero,mul_one,one_mul] using q

theorem siempre (h : ¬Vuelco H n) (t : d≤H) (u : a≤n)
    (v : ∀j<d,0<j → n≤ iterar j a) : Previa d a := by
  intro j b
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases p : j=0
    · simp [p,peso]
    exact firme h (b.le.trans t) (fun i z=>ih i z (z.trans b)) u
      (v j b (Nat.pos_of_ne_zero p))

end CodexBAvocetasElEncuentroQueInvierteLasDosPendientes
#print axioms CodexBAvocetasElEncuentroQueInvierteLasDosPendientes.orden
#print axioms CodexBAvocetasElEncuentroQueInvierteLasDosPendientes.firme
#print axioms CodexBAvocetasElEncuentroQueInvierteLasDosPendientes.siempre
