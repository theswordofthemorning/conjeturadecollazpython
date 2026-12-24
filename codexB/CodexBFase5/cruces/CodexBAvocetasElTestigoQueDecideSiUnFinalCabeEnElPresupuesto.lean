import CodexBAvocetasElMejorPrincipioParaCualquierFinal

/- Codex B · R1770 · Avocetas. Un solo origen basta cuando se fijan las últimas paridades y el largo total. -/
namespace CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto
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

def cima (e : ℕ) : ℚ := (1+∑j ∈ range e,fase j+fase e/3)/4

theorem cumbre (p : Extrema e x) : cima e=coste (e+1) x := by
  have a (j : ℕ) (l : j≤e) : inversa j x=fase j := by rw [inversa,p.1 _ l];rfl
  have v := CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma (e+1) x
  rw [sum_range_succ,sum_congr rfl (fun j h=>a j (mem_range.mp h).le),a e le_rfl] at v
  have w := CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.final_impar p.2
  rw [a e le_rfl] at w
  unfold cima
  linarith only [v,w]

theorem coincide (l : z<2^(i+d+1)) (e : iterar i z≡y [MOD 2^(d+1)]) :
    junta i (d+1) z y=z := by
  rw [add_assoc] at l
  apply CodexBAvocetasSepararDosPalabrasDeParidades.separa (arma ..).1 l
  exact Prod.ext (arma ..).2.1 ((arma ..).2.2.trans e.symm)

def En (e : ℕ) (ω : ℚ) (z : ℕ) :=
  Previa (e+1) z ∧ cima e-coste (e+1) z≤ω

def Admisible (i d y : ℕ) (ω : ℚ) :=
  ∃z<2^(i+d+1),iterar i z≡y [MOD 2^(d+1)] ∧ En (i+d) ω z

theorem cierra (a : Ajusta i d y x)
    (l : cima (i+d)-coste (i+(d+1)) (junta i (d+1) x y)≤ω) :
    Admisible i d y ω := by
  obtain ⟨p,u⟩ := alcanza a
  refine ⟨junta i (d+1) x y,?_,(arma ..).2.2,admite p u.ge,?_⟩
  · rw [add_assoc]
    exact (arma ..).1
  rwa [add_assoc]

theorem decide_final (s : 0<d) (a : Ajusta i d y x) :
    Admisible i d y ω ↔ cima (i+d)-coste (i+(d+1)) (junta i (d+1) x y)≤ω := by
  refine ⟨?_,cierra a⟩
  rintro ⟨z,l,e,p,b⟩
  have t := coincide l e
  have u := (optimo a (show Previa (i+d+1) (junta i (d+1) z y) by rwa [t]) s).1
  rw [t] at u
  rw [←add_assoc] at u ⊢
  exact (sub_le_sub_left u _).trans b

end CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto
#print axioms CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto.cumbre
#print axioms CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto.coincide
#print axioms CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto.cierra
#print axioms CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto.decide_final
