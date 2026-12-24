import CodexBAvocetasSieteEjemplosQueSeparanLasSietePalabras

/- Codex B · R1814 · Avocetas. Si hay una pausa en cualquiera de las dos fechas, el final puede empezar por un par. -/
namespace CodexBAvocetasUnInicioParEnLasDosPrimerasSituaciones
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

theorem maxima (l : 0<d) (u : Pausa (p+1)) :
    ∃x<2^(p+d+2),franja (p+d) x ∧ iterar (p+1) x%2=0 := by
  obtain ⟨x,t,a,b⟩ := hay (p+d+1)
  refine ⟨x,t,(respuesta (d:=p+d) (previa a)).mpr
    (Or.inl ⟨fun j h=>a j (by omega),Or.inr b⟩),?_⟩
  have e := a (p+1+1) (by omega)
  rw [partes,a (p+1) (by omega),u] at e
  omega

theorem breve (l : 0<d) (u : Pausa p) :
    ∃x<2^(p+d+2),franja (p+d) x ∧ iterar (p+1) x%2=0 := by
  obtain ⟨x,t,a⟩ := hay_cambio (by omega : p≤p+d+1) u
  have b : Corto (p+d) p x := by
    refine ⟨by omega,u,?_,?_⟩
    · rw [prefijo a (by omega),ite_eq_left rfl]
    intro j h s
    rw [prefijo a (by omega),ite_eq_right s,add_zero]
  have o := fin a
  rw [partes,prefijo a le_rfl,ite_eq_right (by omega : p+d+1≠p+1),
    ite_eq_right (by omega : p≠p+d+1)] at o
  have f : iterar (p+d+1) x%2=1 := by omega
  refine ⟨x,t,(respuesta (d:=p+d) (valida a)).mpr
    (Or.inr (Or.inl ⟨p,b,Or.inl f⟩)),?_⟩
  have e := prefijo a (by omega : p+1+1≤p+d+1)
  rw [partes,b.2.2.1,ite_eq_right (by omega : p+1+1≠p+1),uno (no_juntas u)] at e
  omega

theorem salto (a : ¬Pausa p) (b : ¬Pausa (p+1)) : 3/4<fase p := by
  have v := (pausa (p+1)).not.mp b
  rw [paso a] at v
  linarith

end CodexBAvocetasUnInicioParEnLasDosPrimerasSituaciones
#print axioms CodexBAvocetasUnInicioParEnLasDosPrimerasSituaciones.maxima
#print axioms CodexBAvocetasUnInicioParEnLasDosPrimerasSituaciones.breve
#print axioms CodexBAvocetasUnInicioParEnLasDosPrimerasSituaciones.salto
