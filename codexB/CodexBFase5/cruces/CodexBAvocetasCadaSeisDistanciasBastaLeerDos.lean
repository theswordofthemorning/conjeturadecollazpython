import CodexBAvocetasRetrocederPorLosEmpatesDeSeparacionPar

/- Codex B · R2080 · Avocetas. Para impedir un empate impar inesperado se comprueban dos posiciones de cada bloque de seis. Las ramas de nueve y once ya tienen un certificado de fecha propio. -/
namespace CodexBAvocetasCadaSeisDistanciasBastaLeerDos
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
open CodexBAvocetasRetrocederPorLosEmpatesDeSeparacionPar (par actual)

def mira (b d : ℕ) := (d == 9) || (d == 11) || excluye b 1 2 3 1 d

def dos (b i : ℕ) := mira b (6*i+3) && mira b (6*i+5)

def tramo (b a : ℕ) : ℕ → Bool
  | 0 => dos b a
  | k+1 => dos b (a+(k+1)) && tramo b a k

def Paquete (b a t : ℕ) := ∀i,a≤ i → i≤t → dos b i=true

theorem recoge (p : tramo b a k=true) : Paquete b a (a+k) := by
  induction k with
  | zero =>
    intro i u v
    rw [show i=a by omega]
    exact p
  | succ k ih =>
    rw [tramo,Bool.and_eq_true] at p
    intro i u v
    rcases v.eq_or_lt with rfl|h
    · exact p.1
    exact ih p.2 _ u (by omega)

theorem une (p : Paquete b a i) (q : Paquete b (i+1) t) : Paquete b a t := by
  intro r v z
  rcases le_or_gt r i with h|h
  · exact p r v h
  exact q r h z

theorem convierte (p : Paquete b 0 (2*J/6)) : Filtro J := by
  intro D l q
  have y := p (D/6) (by omega) (by omega)
  rw [dos,Bool.and_eq_true] at y
  have v : mira b D=true := by
    rcases q with t|t
    · rw [show D=6*(D/6)+3 by omega]
      exact y.1
    rw [show D=6*(D/6)+5 by omega]
    exact y.2
  simp only [mira,Bool.or_eq_true,beq_iff_eq] at v
  rcases v with (r|r)|r
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  exact Or.inr (Or.inr ⟨b,r⟩)

end CodexBAvocetasCadaSeisDistanciasBastaLeerDos
#print axioms CodexBAvocetasCadaSeisDistanciasBastaLeerDos.recoge
#print axioms CodexBAvocetasCadaSeisDistanciasBastaLeerDos.une
#print axioms CodexBAvocetasCadaSeisDistanciasBastaLeerDos.convierte
