import CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia

/- Codex B · R1772 · Avocetas. Bastan los pesos que la guía gana dentro del último tramo. -/
namespace CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal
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

def guiaLocal (r j : ℕ) := minimo (r+j)-minimo r
def Precede (L : ℕ) (G : ℕ → ℕ) (v : ℕ) := ∀j≤L,G j≤peso j v

theorem coincide_final (h : B+d=L) (r x v : ℕ) :
    iterar (r+B) (junta r (L+1) x v)≡iterar B v [MOD 2^(d+1)] := by
  apply mismo_resto
  intro j l
  have t := peso_final (by omega : B+j≤L+1) r x v
  rw [←add_assoc,suma (r+B),peso_final (by omega),suma B] at t
  omega

theorem corte (h : Ras r x) (j v L : ℕ) (u : j≤L) :
    minimo (r+j)≤peso (r+j) (junta r (L+1) x v) ↔ guiaLocal r j≤peso j v := by
  rw [peso_final (by omega),h _ le_rfl,guiaLocal]
  omega

theorem tras_guia (h : Ras r x) :
    Previa (r+L+1) (junta r (L+1) x v) ↔ Precede L (guiaLocal r) v := by
  refine ⟨fun p j l=>(corte h _ _ _ l).mp (limite p (by omega)),?_⟩
  intro p n l
  rcases le_or_gt n r with t|t
  · rw [inicial t,h n t]
    exact piso n
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t.le
  exact minimo_le.mp ((corte h _ _ _ (by omega)).mpr (p j (by omega)))

end CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal
#print axioms CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal.coincide_final
#print axioms CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal.corte
#print axioms CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal.tras_guia
