import CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha

/- Codex B · R1806 · Avocetas. Para empezar al ras basta la primera pausa y después las letras de toda la clave. -/
namespace CodexBAvocetasUnaPausaYLaClaveDelTramoSiguiente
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

def Lectura (d p q : ℕ) := (Pausa p ↔ Pausa q) ∧ Clave d (p+1) (q+1)

theorem inicio (c : Clave (d+1) p q) : Lectura d p q := by
  obtain ⟨t,f⟩ := guia.mp c
  exact ⟨by rw [pausa,pausa,←letra_cero,←letra_cero,t],f⟩

theorem paradas (c : Lectura d p q) (h : j≤d) :
    Pausa (p+j) ↔ Pausa (q+j) := by
  cases j with
  | zero => exact c.1
  | succ j =>
    have v := c.2 j (by omega)
    rw [pausa,pausa,←letra_cero,←letra_cero,show p+j.succ=p+1+j by omega,
      show q+j.succ=q+1+j by omega,v]

theorem pesos (c : Lectura d p q) (h : j≤d+1) :
    minimo (p+j)+minimo q=minimo (q+j)+minimo p := by
  induction j with
  | zero => simp [add_comm]
  | succ j ih =>
    have a := ih (by omega)
    have e := paradas c (by omega : j≤d)
    rw [←add_assoc p,←add_assoc q]
    by_cases v : Pausa (p+j)
    · rw [v,e.mp v,a]
    rw [uno v,uno (mt e.mpr v)]
    omega

theorem quintos (c : Lectura d p q) (h : j<d) (v : Pausa (p+j)) :
    fase (p+j)≤2/5 ↔ fase (q+j)≤2/5 := by
  have e := (caracter.mp (c.2 j h)).2
  rw [show p+1+j=p+j+1 by omega,show q+1+j=q+j+1 by omega,
    doble v,doble ((paradas c h.le).mp v)] at e
  exact ⟨fun z=>by linarith [e.mp (by linarith)],fun z=>by linarith [e.mpr (by linarith)]⟩

theorem octavos (c : Lectura d p q) (h : j+2≤d) (v : Pausa (p+j)) :
    3/8<fase (p+j) ↔ 3/8<fase (q+j) := by
  rw [←not_le,←not_le,←estrecha v,←estrecha ((paradas c (by omega : j≤d)).mp v),
    add_assoc,add_assoc,paradas c h]

end CodexBAvocetasUnaPausaYLaClaveDelTramoSiguiente
#print axioms CodexBAvocetasUnaPausaYLaClaveDelTramoSiguiente.inicio
#print axioms CodexBAvocetasUnaPausaYLaClaveDelTramoSiguiente.paradas
#print axioms CodexBAvocetasUnaPausaYLaClaveDelTramoSiguiente.pesos
#print axioms CodexBAvocetasUnaPausaYLaClaveDelTramoSiguiente.quintos
#print axioms CodexBAvocetasUnaPausaYLaClaveDelTramoSiguiente.octavos
