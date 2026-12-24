import CodexBAvocetasMenosDelDobleEsNecesarioYSuficiente

/- Codex B · R1710 · Avocetas. Para dos ramas ordenadas, la posibilidad de un solo cruce conjunto en las progresiones equivale a una razón menor que dos. En tal caso sólo tres plazos pueden separar dos fechas posibles consecutivas. -/
namespace CodexBAvocetasCuandoLaFechaDelPrimerCruceVuelveConTresPlazos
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
open CodexBAvocetasMenosDelDobleEsNecesarioYSuficiente (MenosDelDoble umbral intervalo franja hay_fecha)

variable {x₁ y₁ z₁ : ℕ}

theorem posible (c : Rama d u x₁ z₁) (e : Rama k v y₁ z₁) (o : Orden d u k v)
    (l : u≤L) (t : v≤L) :
    (∃i p,Paralelas d u k v L x₁ y₁ i p) ↔ MenosDelDoble d u k v := by
  constructor
  · rintro ⟨i,w⟩
    exact tope ((posible_iff c e o l t).mp w)
  intro h
  obtain ⟨a,r,b,s,f⟩ := superior (intervalo o h)
  obtain ⟨i,_,_,w⟩ := hay_fecha o h f (tarde v k)
  exact ⟨i,(posible_iff c e o l t).mpr w⟩

theorem retorno (o : Orden d u k v) (h : MenosDelDoble d u k v)
    (z : Ancho (umbral d u k v) 1 a r b s) (e : Faltan d u k v i) :
    let j := espera (umbral d u k v) 1 a r b s (k+i)
    0<j ∧ Faltan d u k v (i+j) ∧
    (∀l,0<l → l<j → ¬Faltan d u k v (i+l)) ∧ (j=a ∨ j=b ∨ j=a+b) := by
  have f := (franja e.1).mp e
  have g (l : ℕ) : Faltan d u k v (i+l) ↔ Dentro (umbral d u k v) 1 (k+i+l) := by
    rw [franja (e.1.trans (monotono (by omega : k+i≤k+(i+l)))),add_assoc k i l]
  obtain ⟨p,q,w⟩ := regla (intervalo o h) z f
  exact ⟨p,(g _).mpr q,fun l y m u=>w l y m ((g l).mp u),opciones ..⟩

theorem progresiones (c : Rama d u x₁ z₁) (e : Rama k v y₁ z₁) (o : Orden d u k v)
    (l : u≤L) (t : v≤L) (h : MenosDelDoble d u k v) :
    ∃B>0,∀i, v≤minimo (k+i) → ∃j,i≤j ∧ j< i+B ∧
      ∃p<2^(j+1),∀m,Paralelas d u k v L x₁ y₁ j (p+2^(j+1)*m) ∧
      (max d k+j+1≤m → Bajan d k j
        (subir d u L x₁ (p+2^(j+1)*m)) (subir k v L y₁ (p+2^(j+1)*m))) := by
  obtain ⟨a,r,b,s,f⟩ := superior (intervalo o h)
  refine ⟨a+b,by have := f.par.izquierda;omega,fun i g=>?_⟩
  obtain ⟨j,p,q,w⟩ := hay_fecha o h f g
  exact ⟨j,p,q,finales c e o l t w⟩

end CodexBAvocetasCuandoLaFechaDelPrimerCruceVuelveConTresPlazos
#print axioms CodexBAvocetasCuandoLaFechaDelPrimerCruceVuelveConTresPlazos.posible
#print axioms CodexBAvocetasCuandoLaFechaDelPrimerCruceVuelveConTresPlazos.retorno
#print axioms CodexBAvocetasCuandoLaFechaDelPrimerCruceVuelveConTresPlazos.progresiones
