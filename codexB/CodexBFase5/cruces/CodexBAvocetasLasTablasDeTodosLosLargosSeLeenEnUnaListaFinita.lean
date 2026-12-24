import CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes

/- Codex B · R1779 · Avocetas. La lista exacta de tablas posibles se obtiene sin censo de los principios. -/
namespace CodexBAvocetasLasTablasDeTodosLosLargosSeLeenEnUnaListaFinita
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial ultimo conjunto vuelve)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras existe siguiente)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina_coste)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (subaditivo)
open CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra (peso_final paridad restaura)
open CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo (junta_coste escala partida)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas (necesita nivel suficiente minima entra cota admite)
open CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado (envolvente Ajusta faltan posible alcanza realiza_minimo mejor)
open CodexBAvocetasLaVisitaAnteriorPagaLaDiferenciaDeUnPeso (puede separa anterior uno_menos)
open CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio (sube primero orden antes precio)
open CodexBAvocetasElMejorPrincipioParaCualquierFinal (cuenta terminal suma_igual optimo)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (cima cumbre coincide En Admisible cierra decide_final)
open CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia (basta viable limpio universal)
open CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal (guiaLocal coincide_final corte Precede tras_guia)
open CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal (tarifa desplaza aplica evaluacion)
open CodexBAvocetasUnaPreguntaFinitaSobreTodosLosPrincipios (Opcion Lectura traduce)
open CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer (umbral guia doble linea plantilla)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho superior)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (exacto)
open CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito (Grupo encadena extremos derecha izquierda entorno)
open CodexBAvocetasLosMismosCortesParaTodosLosFinales (cortes iguales previa_igual tarifa_igual borde)
open CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes (Plano precio_igual plano lee_final)

def Lista (B d : ℕ) (ω : ℚ) := extremos (borde (B+d) ω)
def Finales (i d : ℕ) (ω : ℚ) (y : ℕ) := Admisible i d y ω

theorem opciones (b : 2^(B+d)≤3^B) (l : 0<d) (s : 0≤ω) (r : ℕ) :
    ∃θ∈Lista B d ω,Finales (r+B) d ω=Plano B d ω θ := by
  obtain ⟨θ,t,_,u⟩ := derecha (borde (B+d) ω) (rango r).1 (rango r).2
  refine ⟨θ,t,?_⟩
  funext y
  apply propext
  exact (lee_final b l r y ω).trans
    (plano (rango r).1 (rango r).2 (mem_filter.mp t).2.1 s u y)

theorem calendario (b : 2^(B+d)≤3^B) (l : 0<d) (s : 0≤ω) (t : θ∈Lista B d ω) :
    ∃H,∀n,∃r,n≤r ∧ r<n+H ∧ Finales (r+B) d ω=Plano B d ω θ := by
  obtain ⟨_,p,q⟩ := mem_filter.mp t
  obtain ⟨H,h⟩ := entorno (borde (B+d) ω) p q
  refine ⟨H,fun n=>?_⟩
  obtain ⟨r,a,e,z⟩ := h n
  refine ⟨r,a,e,?_⟩
  funext y
  apply propext
  exact (lee_final b l r y ω).trans (plano p q (rango r).1 s z y).symm

theorem todas (b : 2^(B+d)≤3^B) (l : 0<d) (s : 0≤ω) (P : (ℕ → Prop) → Prop) :
    (∃r,P (Finales (r+B) d ω)) ↔ ∃θ∈Lista B d ω,P (Plano B d ω θ) := by
  constructor
  · rintro ⟨r,q⟩
    obtain ⟨θ,t,f⟩ := opciones b l s r
    exact ⟨θ,t,f ▸ q⟩
  rintro ⟨θ,t,q⟩
  obtain ⟨H,h⟩ := calendario b l s t
  obtain ⟨r,_,_,e⟩ := h 0
  exact ⟨r,e.symm ▸ q⟩

end CodexBAvocetasLasTablasDeTodosLosLargosSeLeenEnUnaListaFinita
#print axioms CodexBAvocetasLasTablasDeTodosLosLargosSeLeenEnUnaListaFinita.opciones
#print axioms CodexBAvocetasLasTablasDeTodosLosLargosSeLeenEnUnaListaFinita.calendario
#print axioms CodexBAvocetasLasTablasDeTodosLosLargosSeLeenEnUnaListaFinita.todas
