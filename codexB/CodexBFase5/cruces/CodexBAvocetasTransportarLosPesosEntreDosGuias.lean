import CodexBAvocetasUnaPausaYLaClaveDelTramoSiguiente

/- Codex B · R1807 · Avocetas. Los pesos relativos, las paridades y los restos se transportan entre dos guías con la misma lectura. -/
namespace CodexBAvocetasTransportarLosPesosEntreDosGuias
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial ultimo conjunto vuelve)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras existe siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno separadas no_juntas)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (En cima cumbre Admisible)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes (pausa doble paso siempre estrecha tercero)
open CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso (franja)
open CodexBAvocetasLosDosPerfilesInterioresAdmisibles (Corto Largo forma un_paso dos_pasos)
open CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio (sale ancho respuesta)
open CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra (peso_final paridad)
open CodexBAvocetasSustituirTodoElPasadoHastaUnEmpate (cambia)
open CodexBAvocetasUnSoloCambioDePrincipioSirveParaTodosLosPlazosSiguientes (cola permanece)
open CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden (letra letra_cero letra_baja caracter)
open CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion (Clave acuerdan guia)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasUnaPausaYLaClaveDelTramoSiguiente (Lectura paradas inicio pesos quintos octavos)

def Alineados (d p q x y : ℕ) :=
  Ras p x ∧ Ras q y ∧ ∀j≤d+2,peso (p+j) x+minimo q=peso (q+j) y+minimo p

theorem alinea (a : Ras p x) (b : Ras q z) (d : ℕ) :
    Alineados d p q x (junta q (d+2) z (iterar p x)) := by
  refine ⟨a,?_,?_⟩
  · intro j l
    rw [inicial l,b j l]
  · intro j l
    rw [peso_final l,suma,a _ le_rfl,b _ le_rfl]
    omega

theorem letra_igual (a : Alineados d p q x y) (l : j≤d+1) :
    iterar (p+j) x%2=iterar (q+j) y%2 := by
  have u := a.2.2 j (by omega)
  have t := a.2.2 (j+1) (by omega)
  rw [←add_assoc p,←add_assoc q,partes,partes (q+j)] at t
  omega

theorem diferencia (c : Lectura d p q) (a : Alineados d p q x y) (l : j≤d+1) :
    peso (p+j) x+minimo (q+j)=peso (q+j) y+minimo (p+j) := by
  have u := a.2.2 j (by omega)
  have t := pesos c l
  omega

theorem requisitos (c : Lectura d p q) (a : Alineados d p q x y)
    (v : Previa (p+d+2) x) : Previa (q+d+2) y := by
  intro i l
  rcases le_or_gt i q with t|t
  · rw [a.2.1 i t]
    exact piso i
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t.le
  have s := limite v (by omega : p+j<p+d+2)
  have g := diferencia c a (by omega : j≤d+1)
  exact (piso _).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem mismos_restos (a : Alineados d p q x y) (l : j+h≤d+2) :
    iterar (q+j) y≡iterar (p+j) x [MOD 2^h] := by
  apply mismo_resto
  intro i t
  have u := a.2.2 j (by omega)
  have e := a.2.2 (j+i) (by omega)
  rw [←add_assoc p,←add_assoc q,suma (p+j),suma (q+j)] at e
  omega

end CodexBAvocetasTransportarLosPesosEntreDosGuias
#print axioms CodexBAvocetasTransportarLosPesosEntreDosGuias.alinea
#print axioms CodexBAvocetasTransportarLosPesosEntreDosGuias.letra_igual
#print axioms CodexBAvocetasTransportarLosPesosEntreDosGuias.diferencia
#print axioms CodexBAvocetasTransportarLosPesosEntreDosGuias.requisitos
#print axioms CodexBAvocetasTransportarLosPesosEntreDosGuias.mismos_restos
