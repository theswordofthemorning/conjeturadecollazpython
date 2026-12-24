import CodexBAvocetasLaLecturaConservaLaPerdidaAdmisible

/- Codex B · R1810 · Avocetas. Si no hay empate en las dos fechas iniciales, el cambio largo anterior es forzoso y se reconoce por dos avances. -/
namespace CodexBAvocetasLaUnicaExcepcionQueVieneDelPasoAnterior
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial ultimo conjunto vuelve)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras existe siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno separadas no_juntas)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (En cima cumbre Admisible)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes (pausa doble paso siempre estrecha tercero)
open CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso (franja)
open CodexBAvocetasLosDosPerfilesInterioresAdmisibles (Corto Largo forma un_paso dos_pasos)
open CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio (sale ancho respuesta)
open CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra (peso_final paridad)
open CodexBAvocetasSustituirTodoElPasadoHastaUnEmpate (cambia)
open CodexBAvocetasUnSoloCambioDePrincipioSirveParaTodosLosPlazosSiguientes (cola permanece)
open CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden (letra letra_cero letra_baja caracter)
open CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion (Clave acuerdan guia)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasUnaPausaYLaClaveDelTramoSiguiente (Lectura paradas inicio pesos quintos octavos)
open CodexBAvocetasTransportarLosPesosEntreDosGuias (Alineados alinea letra_igual diferencia requisitos mismos_restos)
open CodexBAvocetasDesplazarElUnicoTramoDeExceso (fiel cabe_corto cabe_largo solo doble_exceso)
open CodexBAvocetasLaLecturaConservaLaPerdidaAdmisible (transporta repetir)

theorem juntas (v : franja e x) (l : p+1≤e) (s : peso p x≠minimo p)
    (t : peso (p+1) x≠minimo (p+1)) :
    ∃j,p=j+1 ∧ Largo e j x ∧ 3/8<fase j ∧ fase j≤2/5 := by
  rcases (respuesta (d:=e) v.1).mp v with ⟨u,_⟩|⟨j,u,_⟩|⟨j,u,a,b,_⟩
  · exact (s (u p (by omega))).elim
  · have z : p=j+1 := by
      by_contra z
      exact s (u.2.2.2 p (by omega) z)
    exact (t (u.2.2.2 (p+1) l (by omega))).elim
  have z : p=j+1 := by
    by_contra z
    by_cases w : p=j+2
    · exact t (u.2.2.2.2 (p+1) l (by omega) (by omega))
    exact s (u.2.2.2.2 p (by omega) z w)
  exact ⟨j,z,u,a,b⟩

theorem pasada (a : ¬Pausa (j+1)) (b : ¬Pausa (j+2)) : Pausa j := by
  by_contra z
  apply b
  rw [pausa,paso a,paso z]
  linarith [(rango j).2]

theorem alterna (c : Clave (d+1) (j+1) (k+1)) (r : 0<d) (w : Pausa j)
    (l : 3/8<fase j) : Pausa k := by
  have a := inicio c
  apply pasada
  · exact mt a.1.mpr (no_juntas w)
  have e := paradas a (by omega : 1≤d)
  exact mt e.mpr (mt (estrecha w).mp l.not_ge)

theorem empata (v : franja (p+d) x) (a : p≤j) (b : j≤p+1) (s : peso j x=minimo j) :
    ∃z,Ras p z ∧ franja (p+d) z ∧ iterar (p+1) z≡iterar (p+1) x [MOD 2^(d+1)] := by
  obtain ⟨w,_,t⟩ := existe j
  refine ⟨cambia j (p+d+2-j) w x,?_,?_,?_⟩
  · intro i r
    rw [cambia,inicial (by omega),t _ (by omega)]
  · exact permanece t s (by omega) (by omega) v
  exact cola t s b (by omega)

end CodexBAvocetasLaUnicaExcepcionQueVieneDelPasoAnterior
#print axioms CodexBAvocetasLaUnicaExcepcionQueVieneDelPasoAnterior.juntas
#print axioms CodexBAvocetasLaUnicaExcepcionQueVieneDelPasoAnterior.pasada
#print axioms CodexBAvocetasLaUnicaExcepcionQueVieneDelPasoAnterior.alterna
#print axioms CodexBAvocetasLaUnicaExcepcionQueVieneDelPasoAnterior.empata
