import CodexBAvocetasTransportarLosPesosEntreDosGuias

/- Codex B · R1808 · Avocetas. Las tres formas del perfil interior se trasladan al mismo desplazamiento de la nueva guía. -/
namespace CodexBAvocetasDesplazarElUnicoTramoDeExceso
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
open CodexBAvocetasTransportarLosPesosEntreDosGuias (Alineados alinea letra_igual diferencia requisitos mismos_restos)

theorem fiel (c : Lectura d p q) (a : Alineados d p q x y) (v : Ras (p+d) x) :
    Ras (q+d) y := by
  intro i l
  rcases le_or_gt i q with t|t
  · exact a.2.1 _ t
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t.le
  have e := diferencia c a (by omega : j≤d+1)
  have w := v (p+j) (by omega)
  omega

theorem cabe_corto (a : Ras p x) (v : Corto (p+d) t x) : p≤t := by
  by_contra! u
  have s := a (t+1) (by omega)
  have g := v.2.2.1
  omega

theorem cabe_largo (a : Ras p x) (v : Largo (p+d) t x) : p≤t := by
  by_contra! u
  have s := a (t+1) (by omega)
  have g := v.2.2.1
  omega

theorem solo (c : Lectura d p q) (a : Alineados d p q x y) (v : Corto (p+d) (p+j) x) :
    Corto (q+d) (q+j) y := by
  obtain ⟨l,u,g,s⟩ := v
  refine ⟨by omega,(paradas c (by omega : j≤d)).mp u,?_,?_⟩
  · have e := diferencia c a (by omega : j+1≤d+1)
    rw [←add_assoc p,←add_assoc q] at e
    omega
  intro i t n
  rcases le_or_gt i q with r|r
  · exact a.2.1 _ r
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r.le
  have e := diferencia c a (by omega : k≤d+1)
  have w := s (p+k) (by omega) (by omega)
  omega

theorem doble_exceso (c : Lectura d p q) (a : Alineados d p q x y)
    (v : Largo (p+d) (p+j) x) : Largo (q+d) (q+j) y := by
  obtain ⟨l,u,g,h,s⟩ := v
  refine ⟨by omega,(paradas c (by omega : j≤d)).mp u,?_,?_,?_⟩
  · have e := diferencia c a (by omega : j+1≤d+1)
    rw [←add_assoc p,←add_assoc q] at e
    omega
  · have e := diferencia c a (by omega : j+2≤d+1)
    rw [←add_assoc p,←add_assoc q] at e
    omega
  intro i t n m
  rcases le_or_gt i q with r|r
  · exact a.2.1 _ r
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r.le
  have e := diferencia c a (by omega : k≤d+1)
  have w := s (p+k) (by omega) (by omega) (by omega)
  omega

end CodexBAvocetasDesplazarElUnicoTramoDeExceso
#print axioms CodexBAvocetasDesplazarElUnicoTramoDeExceso.fiel
#print axioms CodexBAvocetasDesplazarElUnicoTramoDeExceso.cabe_corto
#print axioms CodexBAvocetasDesplazarElUnicoTramoDeExceso.cabe_largo
#print axioms CodexBAvocetasDesplazarElUnicoTramoDeExceso.solo
#print axioms CodexBAvocetasDesplazarElUnicoTramoDeExceso.doble_exceso
