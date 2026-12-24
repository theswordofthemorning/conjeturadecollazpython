import CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto

/- Codex B · R1771 · Avocetas. Con un tramo ajustable independiente del largo, cualquier final tiene un óptimo de principio fijo. -/
namespace CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia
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

theorem basta (d : ℕ) : 2^(2*d+d)≤3^(2*d) := by
  rw [show 2*d+d=3*d by omega,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem viable (b : 2^(B+d)≤3^B) (r y : ℕ) :
    necesita (r+B) d y≤minimo r+B := by
  apply le_trans (cota ..)
  rw [add_assoc]
  exact (subaditivo ..).trans (Nat.add_le_add_left (minimo_le.mpr b) _)

theorem limpio (b : 2^(B+d)≤3^B) (a : Ajusta (r+B) d y x) : Ras r x := by
  intro j l
  rw [a j (by omega),envolvente,max_eq_left]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  have p := viable b (j+t) y
  have g := subaditivo j t
  have h : minimo t≤t := minimo_le.mpr (Nat.pow_le_pow_left (by decide) _)
  omega

theorem universal (b : 2^(B+d)≤3^B) (l : 0<d) (r y : ℕ) (ω : ℚ) :
    Admisible (r+B) d y ω ↔
    ∃z<2^(r+B+d+1),iterar (r+B) z≡y [MOD 2^(d+1)] ∧ En (r+B+d) ω z ∧ Ras r z := by
  refine ⟨?_,fun ⟨z,p,e,t,_⟩=>⟨z,p,e,t⟩⟩
  intro h
  have p : necesita (r+B) d y≤r+B := (viable b r y).trans
    (Nat.add_le_add_right (minimo_le.mpr (Nat.pow_le_pow_left (by decide) _)) _)
  obtain ⟨x,_,a,v⟩ := realiza_minimo p
  refine ⟨junta (r+B) (d+1) x y,?_,(arma ..).2.2,⟨v,?_⟩,?_⟩
  · rw [add_assoc]
    exact (arma ..).1
  · rw [add_assoc (r+B)]
    exact (decide_final l a).mp h
  intro j t
  rw [inicial (by omega)]
  exact limpio b a j t

end CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia
#print axioms CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia.basta
#print axioms CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia.viable
#print axioms CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia.limpio
#print axioms CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia.universal
