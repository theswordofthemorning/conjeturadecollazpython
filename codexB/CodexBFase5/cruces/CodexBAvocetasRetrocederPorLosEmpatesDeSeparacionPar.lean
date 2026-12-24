import CodexBAvocetasLasTresPosibilidadesDeUnEmpateQuePrecedeAOtro

/- Codex B · R2079 · Avocetas. Una distancia par antes de la primera reunión obliga a otra igualdad de pesos en la fecha siguiente y a una distancia positiva allí. Se puede aplicar la regla de la fase. -/
namespace CodexBAvocetasRetrocederPorLosEmpatesDeSeparacionPar
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia factoriza)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa rango lee avanza visita)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia descompone bit)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (paso cuenta siguiente)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre impar_siguiente par_siguiente)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (cerrado ninguna excluye)
open CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro (antes)
open CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia (total)
open CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque (Test crece)
open CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes (uno_exacto dos_exacto)
open CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce (queda)
open CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho (identidad_distancia)
open CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres (ternario)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasLaSumaDeUnFinalDespuesDeCualquierVisita (por_fecha suma_cola)
open CodexBAvocetasCualquierEmpateCercanoAlFinalTieneUnaDistanciaAcotada (limite empate)
open CodexBAvocetasLasDosClasesImparesAlVolverAIgualPeso (par_anterior sin_tres obliga)
open CodexBAvocetasElLectorDirectoTambienPermiteExigirLaFechaExacta (fecha destino)
open CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior (nueve once)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosEmpatesImparesCercanosAlFinal (Filtro Formas inicial)
open CodexBAvocetasLasTresPosibilidadesDeUnEmpateQuePrecedeAOtro (previa)

theorem par (h : Paralela L n (n+j)) (t : Rota L n (n+j)) (l : i<L)
    (g : peso i n=peso i (n+j)) (b : distancia i n (n+j)%2=0) :
    i+1<L ∧ peso (i+1) n=peso (i+1) (n+j) ∧
    2*distancia (i+1) n (n+j)=3^(iterar i n%2)*distancia i n (n+j) := by
  have v := bit h l.le
  have a : iterar i (n+j)%2=iterar i n%2 := by omega
  have e : peso (i+1) n=peso (i+1) (n+j) := by rw [partes,partes,a,g]
  have z := siguiente h l
  rw [a,potencia,e,Nat.sub_self,pow_zero,one_mul,Nat.add_right_cancel_iff] at z
  have y : 0<distancia (i+1) n (n+j) := by
    have r := Nat.mul_pos (by positivity : 0<3^(iterar i n%2)) (antes h t l)
    omega
  exact ⟨lt_of_le_of_ne l (fun u=>by rw [u,cerrado h] at y;omega),e,z⟩

theorem actual (p : Filtro J) (a : Test H J) (w : Franja α L n)
    (h : Paralela L n (n+j)) (t : Rota L n (n+j)) (l : i<L) (o : L-i≤H)
    (g : peso i n=peso i (n+j)) :
    Formas (L-i) (distancia i n (n+j)) (relativa α i n) := by
  suffices ∀r i,r=L-i → i<L → r≤H → peso i n=peso i (n+j) →
      Formas r (distancia i n (n+j)) (relativa α i n) from this _ _ rfl l o g
  intro r
  induction r with
  | zero => intro i f u;omega
  | succ r ih =>
    intro i f u v y
    rcases Nat.mod_two_eq_zero_or_one (distancia i n (n+j)) with d|d
    · obtain ⟨z,b,c⟩ := par h t u y d
      have k := ih (i+1) (by omega) z (by omega) b
      exact previa k (rango w u.le) (Nat.mod_two_eq_zero_or_one _) (avanza ..) c
    rw [f]
    exact inicial p a w h t u (by omega) y d

end CodexBAvocetasRetrocederPorLosEmpatesDeSeparacionPar
#print axioms CodexBAvocetasRetrocederPorLosEmpatesDeSeparacionPar.par
#print axioms CodexBAvocetasRetrocederPorLosEmpatesDeSeparacionPar.actual
