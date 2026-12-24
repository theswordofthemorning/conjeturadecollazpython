import CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial

/- Codex B · R1709 · Avocetas. Con pendientes ordenadas, tener razón menor que dos equivale a que las fechas realizables vuelvan en bloques de largo fijo. -/
namespace CodexBAvocetasMenosDelDobleEsNecesarioYSuficiente
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
variable {a b c d e f g h i j k l m n p q r s t u v w A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
variable {x y z α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase positiva suma veces multiplica rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica llega cambia diferente)
open CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos (producto primera segunda hay_giro)
open CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos (cota_simple bajos tope_uno tope_dos)
open CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo (Ajuste corto consigue)
open CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas (subida bajada corta)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho superior inferior cabe)
open CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos (adelante atras antes)
open CodexBAvocetasLasTresFormasDeVolverAlIntervalo (entra disjuntos uno dos combinado)
open CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos (Regreso espera regla tres opciones unico)
open CodexBAvocetasTodaFranjaDeFasesRecibeUnaVisita (algun_paso semilla)
open CodexBAvocetasSiempreSePuedeRetrocederUnoDeLosTresPlazos (quita anterior)
open CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial (inicial cubre frecuente)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (Orden Rama Faltan)
open CodexBAvocetasMoverElDestinoSinRomperLaReunion (subir)
open CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible (Paralelas posible_iff)
open CodexBAvocetasProgresionesConDosPrimerosDescensosEnElMismoDestino (Bajan finales)
open CodexBAvocetasElUmbralExactoDeLaFaseParaCruzarEnPareja (razon tope)
open CodexBAvocetasConUnaRazonDeHastaCuatroTerciosBastanTresFechas (tarde)

def MenosDelDoble (d u k v : ℕ) := 2^k*3^u<2*(2^d*3^v)
def umbral (d u k v : ℕ) : ℚ := 2^k*3^u/(2*(2^d*3^v))

theorem intervalo (o : Orden d u k v) (h : MenosDelDoble d u k v) :
    Intervalo (umbral d u k v) 1 := by
  have a : (2:ℚ)^d*3^v≤2^k*3^u := by exact_mod_cast (show 2^d*3^v≤2^k*3^u from o)
  have g : (2:ℚ)^k*3^u<2*(2^d*3^v) := by
    exact_mod_cast (show 2^k*3^u<2*(2^d*3^v) from h)
  unfold Intervalo umbral
  rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),one_mul]
  exact ⟨by linarith only [a,show (0:ℚ)<2^d*3^v by positivity],g,le_rfl⟩

theorem franja (g : v≤minimo (k+i)) :
    Faltan d u k v i ↔ Dentro (umbral d u k v) 1 (k+i) := by
  rw [razon,Dentro,and_iff_right g,and_iff_left (rango (k+i)).2,
    umbral,fase,factor,div_lt_div_iff₀ (by positivity) (by positivity),mul_comm (2^(k+i):ℚ)]
  norm_cast

theorem hay_fecha (o : Orden d u k v) (h : MenosDelDoble d u k v)
    (z : Ancho (umbral d u k v) 1 a r b s) (g : v≤minimo (k+i)) :
    ∃j,i≤j ∧ j< i+(a+b) ∧ Faltan d u k v j := by
  obtain ⟨t,l,y,w⟩ := cubre (intervalo o h) z (k+i)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k≤t by omega)
  exact ⟨j,by omega,by omega,(franja (g.trans (monotono l))).mpr w⟩

end CodexBAvocetasMenosDelDobleEsNecesarioYSuficiente
#print axioms CodexBAvocetasMenosDelDobleEsNecesarioYSuficiente.intervalo
#print axioms CodexBAvocetasMenosDelDobleEsNecesarioYSuficiente.franja
#print axioms CodexBAvocetasMenosDelDobleEsNecesarioYSuficiente.hay_fecha
