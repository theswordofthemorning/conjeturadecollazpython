import CodexBAvocetasCadaOnceSitiosHayUnaExcepcionYElPlazoEsOptimo

/- Codex B · R1717 · Avocetas. El mayor de los huecos de fase es el menor largo de bloque que garantiza una fecha de cruce posible una vez alcanzado el peso del segundo prefijo. -/
namespace CodexBAvocetasElPlazoMinimoDeLasFechasPosiblesParaDosRamas
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
variable {a b c d e f g h i j k l m n p q r s t u v w A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
variable {x y z α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase positiva suma veces multiplica rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica llega cambia diferente)
open CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos (producto segunda hay_giro)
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
open CodexBAvocetasLasTresFranjasQueDeterminanLaEspera (Bandas bandas entre)
open CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados (Repite veces_en primera ultima centro)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo mayor alcanza necesario)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (vuelve por_debajo exacto)
open CodexBAvocetasDosPausasSeparadasPorDos (Doble valor)
open CodexBAvocetasLosUnicosDosRetornosDeUnaExcepcionDeUnOctavo (octavo no_igual doble ajuste_ocho ocho_once)
open CodexBAvocetasCadaOnceSitiosHayUnaExcepcionYElPlazoEsOptimo (proxima mejor repiten)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (Faltan Orden)
open CodexBAvocetasConUnaRazonDeHastaCuatroTerciosBastanTresFechas (tarde)
open CodexBAvocetasMenosDelDobleEsNecesarioYSuficiente (MenosDelDoble umbral intervalo franja)
open CodexBAvocetasCuandoLaFechaDelPrimerCruceVuelveConTresPlazos (retorno)

def Todas (d u k v B : ℕ) := ∀i,v≤minimo (k+i) → ∃j,i≤j ∧ j< i+B ∧ Faltan d u k v j

theorem plazo (o : Orden d u k v) (h : MenosDelDoble d u k v)
    (z : Ancho (umbral d u k v) 1 a r b s) (B : ℕ) :
    Todas d u k v B ↔ techo (umbral d u k v) 1 a r b s≤B := by
  have e := intervalo o h
  constructor
  · intro g
    obtain ⟨_,_,w⟩ := alcanza e z
    obtain ⟨i,l,_,_,f⟩ := w (k+2*v)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k≤ i by omega)
    obtain ⟨m,p,q,c⟩ := g (j+1) ((tarde v k).trans (monotono (by omega)))
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show j≤m by omega)
    have y := (franja c.1).mp c
    rw [←add_assoc k j t] at y
    exact le_of_not_gt fun g₁=>f.2.2 t (by omega) (by omega) y
  intro g i f
  obtain ⟨j,l,r₁,q⟩ := (exacto e z B).mpr g (k+i)
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (show k≤j by omega)
  exact ⟨p,by omega,by omega,(franja (f.trans (monotono l))).mpr q⟩

theorem realizables (o : Orden d u k v) (h : MenosDelDoble d u k v) :
    ∃B,∀m,Todas d u k v m ↔ B≤m := by
  obtain ⟨a,r,b,s,z⟩ := superior (intervalo o h)
  exact ⟨techo (umbral d u k v) 1 a r b s,plazo o h z⟩

end CodexBAvocetasElPlazoMinimoDeLasFechasPosiblesParaDosRamas
#print axioms CodexBAvocetasElPlazoMinimoDeLasFechasPosiblesParaDosRamas.plazo
#print axioms CodexBAvocetasElPlazoMinimoDeLasFechasPosiblesParaDosRamas.realizables
