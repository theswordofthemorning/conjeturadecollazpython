import CodexBAvocetasCadaListaDePerdidasVuelveConSusRepresentantesLejos

/- Codex B · R1765 · Avocetas. Al prescribir el final todos los requisitos sobre el peso previo se resumen en un máximo. -/
namespace CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas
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

def necesita (i d y : ℕ) :=
  (range (d+1)).sup fun j=>minimo (i+j)-peso j y

theorem nivel : necesita i d y≤w ↔ ∀j≤d,minimo (i+j)≤w+peso j y := by
  rw [necesita,Finset.sup_le_iff]
  simp only [mem_range,Nat.lt_succ_iff,Nat.sub_le_iff_le_add]

theorem suficiente (i d y : ℕ) (l : j≤d) :
    minimo (i+j)≤necesita i d y+peso j y := nivel.mp le_rfl j l

theorem minima (i d y : ℕ) : minimo i≤necesita i d y := by
  simpa [peso] using suficiente i d y (Nat.zero_le d)

theorem entra (v : Previa (i+d+1) (junta i (d+1) x y)) :
    Previa (i+1) x ∧ necesita i d y≤peso i x := by
  constructor
  · intro j l
    have t := v j (by omega)
    rwa [inicial (by omega)] at t
  apply nivel.mpr
  intro j l
  have t := limite v (show i+j< i+d+1 by omega)
  rwa [peso_final (by omega)] at t

theorem cota (i d y : ℕ) : necesita i d y≤minimo (i+d) := by
  exact nivel.mpr fun _ l=>(monotono (by omega)).trans (Nat.le_add_right ..)

theorem admite (v : Previa (i+1) x) (t : necesita i d y≤peso i x) :
    Previa (i+d+1) (junta i (d+1) x y) := by
  intro n l
  rcases le_or_gt n i with u|u
  · rw [inicial u]
    exact v _ (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u.le
  rw [peso_final (by omega)]
  exact minimo_le.mp (nivel.mp t j (by omega))

end CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas
#print axioms CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas.nivel
#print axioms CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas.suficiente
#print axioms CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas.minima
#print axioms CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas.entra
#print axioms CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas.cota
#print axioms CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas.admite
