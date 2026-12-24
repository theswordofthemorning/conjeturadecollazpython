import CodexBAvocetasUnaPruebaFinitaParaTodosLosEmpatesImparesCercanosAlFinal

/- Codex B · R2078 · Avocetas. Al retroceder un paso de paridades iguales, la fase y la divisibilidad por tres dejan exactamente tres enlaces posibles en la lista de cinco fechas. -/
namespace CodexBAvocetasLasTresPosibilidadesDeUnEmpateQuePrecedeAOtro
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

theorem previa (g : Formas r D β) (p : 1≤γ ∧ γ<3) (l : b=0 ∨ b=1)
    (f : 2*β=3^b*γ) (q : 2*D=3^b*d) : Formas (r+1) d γ := by
  rcases l with rfl|rfl
  · rw [pow_zero,one_mul] at f
    rw [pow_zero,one_mul] at q
    rcases g with ⟨rfl,rfl,t,z⟩|⟨rfl,rfl,t,z⟩|⟨rfl,rfl,t,z⟩|⟨rfl,rfl,t,z⟩|⟨rfl,rfl,t,z⟩
    · linarith only [f,t,p.2]
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by linarith only [t,f],p.2⟩))
    · linarith only [f,t,p.2]
    · linarith only [f,t,p.2]
    linarith only [f,t,p.2]
  rw [pow_one] at f q
  rcases g with ⟨rfl,rfl,t,z⟩|⟨rfl,rfl,t,z⟩|⟨rfl,rfl,t,z⟩|⟨rfl,rfl,t,z⟩|⟨rfl,rfl,t,z⟩
  · exact Or.inr (Or.inl ⟨rfl,by omega,by linarith only [t,f],by linarith only [z,f]⟩)
  · linarith only [f,z,p.1]
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by linarith only [t,f],by linarith only [z,f]⟩)))
  · omega
  omega

end CodexBAvocetasLasTresPosibilidadesDeUnEmpateQuePrecedeAOtro
#print axioms CodexBAvocetasLasTresPosibilidadesDeUnEmpateQuePrecedeAOtro.previa
