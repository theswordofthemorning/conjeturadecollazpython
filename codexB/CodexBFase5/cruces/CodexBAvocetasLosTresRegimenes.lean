import CodexBAvocetasCuatroPasosPorPesoAdicional

/- Codex B · R1043 · Avocetas. Para cada longitud hay un primer peso computable. Por debajo no hay rachas, en él se repite una tabla y por encima se cubren todas las unidades a partir de una cota explícita. -/
namespace CodexBAvocetasLosTresRegimenes
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas)
variable {H W L M C D : ℕ}
open CodexBAvocetasLaDistanciaDeDosVecinos (Juntos Cerca unitario distancia)
open CodexBAvocetasUnaTandaComunDePares (iguala)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor conserva varios)
open CodexBAvocetasElLimiteDeLaPrimeraCopia (limiteComun vecinos tramo)
open CodexBAvocetasLasSieteFirmas (ceros)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)
open CodexBAvocetasElTramoNoCruzaElCorte (proyecta)
open CodexBAvocetasYaNoNacenRachas (recorta)
open CodexBAvocetasElAlgoritmoDelMargen (racha lectura)
open CodexBAvocetasUnaAlturaParaElPesoMinimo (Hay bajos avanza reduce una decide_peso)
open CodexBAvocetasLosDosExtremosDeUnaFirma (par non)
open CodexBVentanaTernaria (largo potencia periodo)
open CodexBAvocetasLaPrimeraRacha (Minimo positiva cotas hay anterior)
open CodexBAvocetasElPeriodoDeLasRachasMinimas (tira recoge multiplica repite vuelta)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasLaTablaDeLasAusencias (coloca tabla calcula)
open CodexBAvocetasUnImparEnLaPosicionElegida (impar_final inserta exponente)
open CodexBAvocetasDeUnaRachaATodasLasUnidades (satura elige_pares antes)
open CodexBAvocetasCuatroPasosPorPesoAdicional (aumenta superiores)
open CodexBAvocetasLaPruebaFinitaDeUnMargen (Copia Pendientes minimo techo)

theorem tres_casos (p : 1≤L) :
    ∃ w, Minimo L (w+1) ∧
      (∀ u≤w, ∀ d y, ¬Racha d u y L) ∧
      (∀ d≥limiteComun (w+1), ∀ y,
        Racha (d+largo w) (w+1) y L ↔ Racha d (w+1) y L) ∧
      (∀ j d, limiteComun (w+1)+largo (w+1)+4*j≤d → Semillas L (w+2+j) d) := by
  obtain ⟨W,h⟩ := CodexBAvocetasLaPrimeraRacha.existe L
  obtain ⟨y,t⟩ := hay p h
  have v := positiva t
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : W≠0)
  refine ⟨w,h,?_,fun d l y=>vuelta p h l,?_⟩
  · intro u e d z g
    have := h.2 u ⟨d,u,z,le_rfl,g⟩
    omega
  intro j d l z a b
  exact todas (by omega) (CodexBAvocetasCuatroPasosPorPesoAdicional.propaga t j) l z a b

theorem solo_una (h : Racha d W x L) :
    Copia L (W+1) (d+largo W-(W+1)) :=
  techo (by omega) (satura h le_rfl) (by omega)

theorem finita (h : Racha d W x L) :
    Copia L (W+1) C ↔ Pendientes L (W+1) (d+largo W) C :=
  minimo (by omega) (satura h le_rfl)

end CodexBAvocetasLosTresRegimenes
#print axioms CodexBAvocetasLosTresRegimenes.tres_casos
#print axioms CodexBAvocetasLosTresRegimenes.solo_una
#print axioms CodexBAvocetasLosTresRegimenes.finita
