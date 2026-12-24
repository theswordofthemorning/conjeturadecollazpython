import CodexBAvocetasUnInicioParEnLasDosPrimerasSituaciones

/- Codex B · R1815 · Avocetas. La banda de dos quintos permite cambiar 011 por 110 y volver a la guía en las posiciones siguientes. -/
namespace CodexBAvocetasConstruirElDesvioQueComienzaAntes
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
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa)
open CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema (Cambio hay_cambio prefijo fin valida)
open CodexBAvocetasLaUnicaExcepcionQueVieneDelPasoAnterior (juntas pasada)
open CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla (Tabla misma)
open CodexBAvocetasSieteEjemplosQueSeparanLasSietePalabras (identifica)
open CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha (Desde Exacta cuenta frecuente)
open CodexBAvocetasUnInicioParEnLasDosPrimerasSituaciones (maxima breve salto)

def perfil (t i : ℕ) := minimo i+(if i=t+1 ∨ i=t+2 then 1 else 0)

theorem posible_extenso (u : Pausa t) (v : 3/8<fase t) (e : ℕ) :
    Posible (perfil t) e := by
  have a : minimo (t+1)=minimo t := u
  have b := uno (mt (estrecha u).mp v.not_ge)
  refine ⟨?_,?_⟩
  · simp [perfil,show minimo 0=0 by decide +kernel]
  intro j _
  have c := siguiente j
  rw [perfil,perfil]
  by_cases l : j=t
  · subst j
    simp [a]
  by_cases h : j=t+2
  · subst j
    simp [b]
  split <;> split <;> omega

theorem extensa (l : t+2≤e) (u : Pausa t) (v : 3/8<fase t) (r : fase t≤2/5) :
    ∃x<2^(e+2),franja e x ∧ iterar (t+2) x%2=0 := by
  obtain ⟨z,_,g⟩ := realiza (posible_extenso u v (e+1))
  let x := junta (e+1) 1 z 1
  have a (j : ℕ) (h : j≤e+1) : peso j x=perfil t j :=
    (inicial h ..).trans (g j h)
  have b : Previa (e+2) x := by
    intro j m
    rw [a _ (by omega),perfil]
    exact (piso j).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have s : Largo e t x := by
    refine ⟨l,u,?_,?_,?_⟩
    · simp [a _ (by omega : t+1≤e+1),perfil]
    · simp [a _ (by omega : t+2≤e+1),perfil]
    intro j h f k
    rw [a _ (by omega),perfil,ite_eq_right (not_or.mpr ⟨f,k⟩),add_zero]
  have m : peso (e+1) x=minimo (e+1) := by
    rw [a _ le_rfl,perfil,ite_eq_right (by omega),add_zero]
  have o : iterar (e+1) x%2=1 := by
    simpa [x] using (arma (e+1) 1 z 1).2.2
  refine ⟨x,(arma ..).1,(respuesta b).mpr (Or.inr (Or.inr ⟨t,s,v,r,m,o⟩)),?_⟩
  have c := a (t+2+1) (by omega)
  rw [partes,s.2.2.2.1,perfil,ite_eq_right (by omega),uno (mt (estrecha u).mp v.not_ge)] at c
  omega

end CodexBAvocetasConstruirElDesvioQueComienzaAntes
#print axioms CodexBAvocetasConstruirElDesvioQueComienzaAntes.posible_extenso
#print axioms CodexBAvocetasConstruirElDesvioQueComienzaAntes.extensa
