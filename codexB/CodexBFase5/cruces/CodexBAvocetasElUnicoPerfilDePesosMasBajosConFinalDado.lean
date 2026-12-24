import CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas

/- Codex B · R1766 · Avocetas. Se deja para el final el tramo necesario de unos. -/
namespace CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado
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

def envolvente (i w j : ℕ) := max (minimo j) (w+j-i)
def Ajusta (i d y x : ℕ) := ∀j≤ i,peso j x=envolvente i (necesita i d y) j

theorem faltan (l : j≤ i) (x : ℕ) : peso i x+j≤peso j x+i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [suma]
  have a := pocos k (iterar j x)
  omega

theorem posible (t : w≤ i) : Posible (envolvente i w) i := by
  constructor
  · simp [envolvente,minimo,t]
  intro j _
  have a := siguiente j
  unfold envolvente
  omega

theorem alcanza (a : Ajusta i d y x) :
    Previa (i+1) x ∧ peso i x=necesita i d y := by
  constructor
  · intro j l
    rw [a _ (by omega)]
    exact minimo_le.mp (le_max_left ..)
  rw [a _ le_rfl,envolvente,Nat.add_sub_cancel,max_eq_right (minima ..)]

theorem realiza_minimo (p : necesita i d y≤ i) :
    ∃x<2^i,Ajusta i d y x ∧ Previa (i+d+1) (junta i (d+1) x y) := by
  obtain ⟨x,l,a⟩ := realiza (posible p)
  obtain ⟨v,u⟩ := alcanza (show Ajusta i d y x from a)
  exact ⟨x,l,a,admite v u.ge⟩

theorem mejor (a : Ajusta i d y x) (v : Previa (i+d+1) (junta i (d+1) z y))
    (l : j≤ i) : peso j x≤peso j z := by
  obtain ⟨g,p⟩ := entra v
  rw [a _ l,envolvente]
  exact max_le (limite g (by omega)) (by have t := faltan l z;omega)

end CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado
#print axioms CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado.faltan
#print axioms CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado.posible
#print axioms CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado.alcanza
#print axioms CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado.realiza_minimo
#print axioms CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado.mejor
