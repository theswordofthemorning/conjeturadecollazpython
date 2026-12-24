import CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer

/- Codex B · R1776 · Avocetas. En cada celda se puede usar su extremo derecho y se puede volver con plazo acotado. -/
namespace CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito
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

def Grupo (F : Finset ℚ) (α β : ℚ) := ∀t∈F,α≤t ↔ β≤t

theorem encadena {F : Finset ℚ} (h : Grupo F α β) (g : Grupo F β γ) :
    Grupo F α γ := fun t l=>(h t l).trans (g t l)

def extremos (F : Finset ℚ) := (insert (1:ℚ) F).filter fun t=>1/3<t ∧ t≤1

theorem derecha (F : Finset ℚ) (l : 1/3<θ) (p : θ≤1) :
    ∃t∈extremos F,θ≤t ∧ Grupo F θ t := by
  let A := (insert (1:ℚ) F).filter fun t=>θ≤t
  have e : (1:ℚ)∈A := mem_filter.mpr ⟨mem_insert_self ..,p⟩
  let t := A.min' ⟨_,e⟩
  obtain ⟨u,v⟩ := mem_filter.mp (min'_mem A ⟨_,e⟩)
  have h : t≤1 := min'_le A _ e
  refine ⟨t,mem_filter.mpr ⟨u,l.trans_le v,h⟩,v,fun b x=>⟨?_,v.trans⟩⟩
  exact fun z=>min'_le A b (mem_filter.mpr ⟨mem_insert_of_mem x,z⟩)

theorem izquierda (F : Finset ℚ) (l : 1/3<θ) (p : θ≤1) :
    ∃u,Intervalo u θ ∧ ∀v,u<v → v≤θ → Grupo F θ v := by
  let A := (insert (1/3:ℚ) F).filter fun t=>t<θ
  have e : (1/3:ℚ)∈A := mem_filter.mpr ⟨mem_insert_self ..,l⟩
  let t := A.max' ⟨_,e⟩
  have h : t<θ := (mem_filter.mp (max'_mem A ⟨_,e⟩)).2
  refine ⟨t,⟨le_max' A _ e,h,p⟩,?_⟩
  intro v a b u x
  refine ⟨b.trans,?_⟩
  intro g
  by_contra! z
  have f : u≤t := le_max' A u (mem_filter.mpr ⟨mem_insert_of_mem x,z⟩)
  exact a.not_ge (g.trans f)

theorem entorno (F : Finset ℚ) (l : 1/3<θ) (p : θ≤1) :
    ∃H,∀n,∃i,n≤ i ∧ i<n+H ∧ Grupo F θ (fase i) := by
  obtain ⟨u,h,t⟩ := izquierda F l p
  obtain ⟨a,r,b,s,z⟩ := superior h
  refine ⟨techo u θ a r b s,fun n=>?_⟩
  obtain ⟨i,g,q,v,w⟩ := (exacto h z _).mpr le_rfl n
  exact ⟨i,g,q,t _ v w⟩

end CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito
#print axioms CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito.encadena
#print axioms CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito.derecha
#print axioms CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito.izquierda
#print axioms CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito.entorno
