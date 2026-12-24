import CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior

/- Codex B · R2077 · Avocetas. Una cota de suma y el descarte en dos clases de restos dejan sólo dos finales al discrepar las paridades después de un empate. No se exige techo de exceso. -/
namespace CodexBAvocetasUnaPruebaFinitaParaTodosLosEmpatesImparesCercanosAlFinal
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

def Filtro (J : ℕ) := ∀D≤2*J,D%6=3 ∨ D%6=5 →
  D=9 ∨ D=11 ∨ ∃b,excluye b 1 2 3 1 D=true

def Formas (r D : ℕ) (β : ℚ) :=
  (r=32 ∧ D=9 ∧ 2≤β ∧ β<9/4) ∨
  (r=33 ∧ D=6 ∧ 4/3≤β ∧ β<3/2) ∨
  (r=34 ∧ D=12 ∧ 8/3≤β ∧ β<3) ∨
  (r=35 ∧ D=8 ∧ 16/9≤β ∧ β<2) ∨
  (r=37 ∧ D=11 ∧ 2≤β ∧ β<3)

theorem inicial (p : Filtro J) (a : Test H J) (w : Franja α L n)
    (h : Paralela L n (n+j)) (t : Rota L n (n+j)) (l : i<L) (o : L-i≤H)
    (g : peso i n=peso i (n+j)) (b : distancia i n (n+j)%2=1) :
    Formas (L-i) (distancia i n (n+j)) (relativa α i n) := by
  obtain ⟨y,v⟩ := obliga w h l g b
  have c := empate w h l.le o a g
  have q : potencia i n (n+j)=1 := by rw [potencia,g,Nat.sub_self,pow_zero]
  have r := (rango w l.le).2
  rcases p _ c v with z|z|⟨k,x⟩
  · obtain ⟨u,f⟩ := nueve w h t l q z y
    exact Or.inl ⟨u,z,y,f⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨once w h t l q z y,z,y,r⟩)))
  have e : Entre 1 2 3 (relativa α i n) := by unfold Entre;norm_num;exact ⟨y,r⟩
  have f := ninguna w h l.le (by decide : 0<1) e k
  rw [q,x] at f
  contradiction

end CodexBAvocetasUnaPruebaFinitaParaTodosLosEmpatesImparesCercanosAlFinal
#print axioms CodexBAvocetasUnaPruebaFinitaParaTodosLosEmpatesImparesCercanosAlFinal.inicial
