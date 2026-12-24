import CodexBAvocetasElEncuentroQueInvierteLasDosPendientes

/- Codex B · R1620 · Avocetas. Basta descartar los vuelcos a ambos lados de un origen para resolver todas las preguntas en el cuadrado de plazos de ese origen. -/
namespace CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo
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

theorem evita (h : ¬Vuelco H n) : Acuerdo H H n := by
  intro D l K t
  constructor
  · intro r
    obtain ⟨d,u,k,g,v⟩ := (por_esquinas ..).mp r
    obtain ⟨x,p,e⟩ := v.1
    have b : Previa k x := by
      apply siempre h (g.trans t) p.le
      intro j a _
      by_contra! c
      obtain ⟨i,w⟩ := Nat.exists_eq_add_of_le a.le
      have q : Cita n d i := ⟨_,c,by rw [←sumar,←w,e]⟩
      exact (show i<k by omega).ne (v.2 d le_rfl i (by omega) q).2
    have z := orden h (g.trans t) (u.trans l) b p.le le_rfl e.symm
    exact ⟨d,u,k,g,x,e,z.lt_or_eq.imp_right fun y=>⟨y,p⟩⟩
  rintro ⟨d,u,k,g,x,e,z⟩
  by_contra r
  have b : n≤x := le_of_not_gt fun p=>r ⟨d,u,k,g,x,p,e⟩
  have f : Previa d n := siempre h (u.trans l) le_rfl
    fun j a _=>le_of_not_gt fun y=>r ⟨j,a.le.trans u,0,Nat.zero_le _,eje.mpr y⟩
  rcases z with q|⟨_,q⟩
  · exact q.not_ge (orden h (u.trans l) (g.trans t) f le_rfl b e)
  exact q.not_ge b

theorem exige_vuelco (p : ¬Acuerdo H H n) : Vuelco H n :=
  Classical.byContradiction fun h=>p (evita h)

end CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo
#print axioms CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo.evita
#print axioms CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo.exige_vuelco
