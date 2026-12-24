import CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal

/- Codex B · R1773 · Avocetas. El coste relativo de cada palabra queda fijo dentro de una misma guía local. -/
namespace CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal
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

def tarifa (L : ℕ) (G : ℕ → ℕ) (v : ℕ) : ℚ :=
  (1+∑j ∈ range L,factor j (G j)+factor L (G L)/3)/4-coste (L+1) v

theorem desplaza (r L : ℕ) :
    cima (r+L)=(1+∑j ∈ range r,fase j+fase r*
      ((∑j ∈ range L,factor j (guiaLocal r j))+factor L (guiaLocal r L)/3))/4 := by
  have t (j : ℕ) : fase (r+j)=fase r*factor j (guiaLocal r j) :=
    CodexBAvocetasUnaSolaNormalizacionEnCadaFecha.cambia ..
  rw [cima,sum_range_add,show ∑j ∈ range L,fase (r+j)=∑j ∈ range L,fase r*factor j (guiaLocal r j) from sum_congr rfl (fun j _=>t j),t L,mul_add,mul_sum]
  ring

theorem aplica (h : Ras r x) (L v : ℕ) :
    cima (r+L)-coste (r+L+1) (junta r (L+1) x v)=fase r*tarifa L (guiaLocal r) v := by
  have e := precio r (L+1) x v
  have f (j : ℕ) (l : j≤r) : inversa j x=fase j := by rw [inversa,h _ l];rfl
  rw [sum_congr rfl (fun j l=>f j (mem_range.mp l).le),f r le_rfl] at e
  rw [desplaza,add_assoc r L,tarifa]
  linarith only [e]

theorem evaluacion (h : Ras r x) :
    En (r+L) ω (junta r (L+1) x v) ↔
      Precede L (guiaLocal r) v ∧ fase r*tarifa L (guiaLocal r) v≤ω := by
  rw [En,tras_guia h,aplica h]

end CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal
#print axioms CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal.desplaza
#print axioms CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal.aplica
#print axioms CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal.evaluacion
