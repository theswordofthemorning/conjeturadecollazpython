import CodexBAvocetasCadaTablaPermiteRecuperarSuClave

/- Codex B · R1819 · Avocetas. Un bloque de H tablas se distingue igual que una sola tabla de h+H-1 pasos. Bastan ventanas de tres. -/
namespace CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo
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
open CodexBAvocetasConstruirElDesvioQueComienzaAntes (perfil posible_extenso extensa)
open CodexBAvocetasLaPresenciaDeUnRestoParLeeElCorteDeCuatroQuintos (puede_par necesita_par par primera_letra)
open CodexBAvocetasQuitarElPrimerBitSinPerderNingunaOpcion (avanza proyecta menor)
open CodexBAvocetasCadaTablaPermiteRecuperarSuClave (tres_quintos antes regresa exacta cuenta_tablas)

def bloque (h H p : ℕ) (j : Fin H) := Tabla h (p+j.val)

theorem juntar (s : 0<h) (r : 0<H) :
    Clave (h+H-1) p q ↔ ∀j<H,Clave h (p+j) (q+j) := by
  constructor
  · intro c j t k l
    rw [add_assoc p,add_assoc q]
    exact c (j+k) (by omega)
  intro c i t
  let j := min i (H-1)
  have a : j<H := by unfold j;omega
  have b : i-j<h := by unfold j;omega
  have g := c j a (i-j) b
  rw [show p+j+(i-j)=p+i by unfold j;omega,show q+j+(i-j)=q+i by unfold j;omega] at g
  exact g

theorem lectura_completa (s : 3≤h) (r : 0<H) (b : 1≤B) :
    Exacta B (h+H-1) (bloque h H) := by
  intro p q l t
  rw [juntar (by omega : 0<h) r]
  constructor
  · intro g j a
    exact regresa (by omega) (by omega) s (congrFun g ⟨j,a⟩)
  intro v
  funext j
  exact misma (by omega) (by omega) (by omega) (v j.val j.isLt)

theorem equivalente (s : 3≤h) (r : 0<H) (l : 0<p) (t : 0<q) :
    bloque h H p=bloque h H q ↔ Tabla (h+H-1) p=Tabla (h+H-1) q :=
  (lectura_completa s r le_rfl p q l t).trans ((exacta (by omega) le_rfl) p q l t).symm

theorem tres (s : 3≤h) (l : 0<p) (t : 0<q) :
    bloque 3 (h-2) p=bloque 3 (h-2) q ↔ Tabla h p=Tabla h q := by
  rw [equivalente le_rfl (by omega) l t,show 3+(h-2)-1=h by omega]

theorem cuenta_bloques (s : 3≤h) (r : 0<H) (b : 1≤B) :
    (Desde B (bloque h H)).ncard=2*(h+H)-1 := by
  rw [cuenta (lectura_completa s r b)]
  omega

end CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo
#print axioms CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo.juntar
#print axioms CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo.lectura_completa
#print axioms CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo.equivalente
#print axioms CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo.tres
#print axioms CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo.cuenta_bloques
