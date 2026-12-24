import CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal

/- Codex B · R1774 · Avocetas. El mismo repertorio finito de finales sirve para todo largo posterior. -/
namespace CodexBAvocetasUnaPreguntaFinitaSobreTodosLosPrincipios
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

def Opcion (B d y : ℕ) (G : ℕ → ℕ) (v : ℕ) :=
  v<2^(B+d+1) ∧ iterar B v≡y [MOD 2^(d+1)] ∧ Precede (B+d) G v

def Lectura (B d y : ℕ) (G : ℕ → ℕ) (θ ω : ℚ) :=
  ∃v,Opcion B d y G v ∧ θ*tarifa (B+d) G v≤ω

theorem traduce (b : 2^(B+d)≤3^B) (l : 0<d) (r y : ℕ) (ω : ℚ) :
    Admisible (r+B) d y ω ↔ Lectura B d y (guiaLocal r) (fase r) ω := by
  obtain ⟨x,_,h⟩ := existe r
  have e : r+B+d=r+(B+d) := add_assoc ..
  have f : r+B+d+1=r+(B+d+1) := by omega
  rw [universal b l]
  constructor
  · rintro ⟨z,u,p,w,t⟩
    rw [f] at u
    obtain ⟨v,q,rfl⟩ := restaura h t u
    rw [e] at w
    obtain ⟨c,g⟩ := (evaluacion h).mp w
    exact ⟨v,⟨q,(coincide_final (B:=B) (d:=d) rfl r x v).symm.trans p,c⟩,g⟩
  rintro ⟨v,⟨_,p,c⟩,g⟩
  refine ⟨junta r (B+d+1) x v,?_,(coincide_final rfl r x v).trans p,?_,?_⟩
  · rw [f]
    exact (arma ..).1
  · rw [e]
    exact (evaluacion h).mpr ⟨c,g⟩
  exact CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra.primera h _ _

end CodexBAvocetasUnaPreguntaFinitaSobreTodosLosPrincipios
#print axioms CodexBAvocetasUnaPreguntaFinitaSobreTodosLosPrincipios.traduce
