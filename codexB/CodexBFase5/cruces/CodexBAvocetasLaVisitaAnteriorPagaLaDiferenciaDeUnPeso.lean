import CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado

/- Codex B · R1767 · Avocetas. Si el final empieza en par, el penúltimo inverso del principio ya paga la última diferencia. -/
namespace CodexBAvocetasLaVisitaAnteriorPagaLaDiferenciaDeUnPeso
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

theorem puede (i d y : ℕ) :
    (∃z,Previa (i+d+1) (junta i (d+1) z y)) ↔ necesita i d y≤ i := by
  refine ⟨fun ⟨z,v⟩=>(entra v).2.trans (pocos ..),?_⟩
  intro t
  obtain ⟨z,_,_,v⟩ := realiza_minimo t
  exact ⟨z,v⟩

theorem separa (j : ℕ) : minimo j<minimo (j+2) := by
  have p : 3^minimo j<3*2^j := by
    have q := (rango j).1
    rw [fase,factor,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at q
    exact_mod_cast q
  exact lt_of_not_ge fun t=>by
    have q := minimo_le.mp t
    rw [pow_add] at q
    omega

theorem anterior (p : y%2=0) (l : 0<d) (j : ℕ) :
    minimo j<necesita (j+1) d y := by
  have v := suficiente (j+1) d y (by omega : 1≤d)
  rw [partes] at v
  simp only [iterar,peso,p,add_zero] at v
  exact (separa j).trans_le v

theorem uno_menos (a : Ajusta (j+1) d y x) (u : minimo j<necesita (j+1) d y) :
    peso (j+1) x=peso j x+1 := by
  rw [(alcanza a).2,a j (by omega),envolvente]
  omega

end CodexBAvocetasLaVisitaAnteriorPagaLaDiferenciaDeUnPeso
#print axioms CodexBAvocetasLaVisitaAnteriorPagaLaDiferenciaDeUnPeso.puede
#print axioms CodexBAvocetasLaVisitaAnteriorPagaLaDiferenciaDeUnPeso.separa
#print axioms CodexBAvocetasLaVisitaAnteriorPagaLaDiferenciaDeUnPeso.anterior
#print axioms CodexBAvocetasLaVisitaAnteriorPagaLaDiferenciaDeUnPeso.uno_menos
