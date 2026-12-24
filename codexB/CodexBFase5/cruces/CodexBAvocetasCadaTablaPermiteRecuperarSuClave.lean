import CodexBAvocetasQuitarElPrimerBitSinPerderNingunaOpcion

/- Codex B · R1818 · Avocetas. La clave equivale a la tabla para todo largo desde tres. La cuenta exacta es dos veces el largo más uno. -/
namespace CodexBAvocetasCadaTablaPermiteRecuperarSuClave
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

theorem tres_quintos (s : 3≤h) (c : Clave h p q) :
    3/5<fase p ↔ 3/5<fase q := by
  have a : Pausa p ↔ Pausa q := by
    rw [pausa,pausa,←letra_cero,←letra_cero]
    exact iff_of_eq (congrArg (fun z=>z=0) (c 0 (by omega)))
  have b : Pausa (p+1) ↔ Pausa (q+1) := by
    rw [pausa,pausa,←letra_cero,←letra_cero,c 1 (by omega)]
  by_cases u : Pausa p
  · have l := (pausa p).mp u
    have r := (pausa q).mp (a.mp u)
    exact iff_of_false (by linarith) (by linarith)
  have v := mt a.mpr u
  by_cases l : Pausa (p+1)
  · have e := (caracter.mp (c 2 (by omega))).2
    rw [doble l,doble (b.mp l),paso u,paso v] at e
    rw [←not_le,←not_le]
    exact not_congr ⟨fun z=>by linarith [e.mp (by linarith)],
      fun z=>by linarith [e.mpr (by linarith)]⟩
  exact iff_of_true (by linarith [salto u l]) (by linarith [salto v (mt b.mpr l)])

theorem antes (u : fase p≤4/5) : Pausa p ↔ 3/5<fase (p+1) := by
  constructor
  · intro h
    rw [doble h]
    linarith [(rango p).1]
  intro h
  by_contra t
  rw [paso t] at h
  linarith

theorem regresa (l : 0<p) (r : 0<q) (s : 3≤h) (c : Tabla h p=Tabla h q) :
    Clave h p q := by
  induction h, s using Nat.le_induction generalizing p q with
  | base => exact identifica l r c
  | succ h g ih =>
    have t := ih (by omega : 0<p+1) (by omega : 0<q+1) (menor (by omega) c)
    have e : fase p≤4/5 ↔ fase q≤4/5 := by
      rw [←primera_letra (h:=h+1) l (by omega),←primera_letra (h:=h+1) r (by omega),c]
    refine guia.mpr ⟨caracter.mpr ⟨?_,e⟩,t⟩
    by_cases u : fase p≤4/5
    · rw [←pausa,←pausa,antes u,antes (e.mp u),tres_quintos g t]
    have v := mt e.mpr u
    exact iff_of_false (by linarith) (by linarith)

theorem exacta (s : 3≤h) (b : 1≤B) : Exacta B h (Tabla h) :=
  fun _ _ l r=>⟨regresa (by omega) (by omega) s,misma (by omega) (by omega) (by omega)⟩

theorem cuenta_tablas (s : 3≤h) (b : 1≤B) : (Desde B (Tabla h)).ncard=2*h+1 :=
  cuenta (exacta s b)

end CodexBAvocetasCadaTablaPermiteRecuperarSuClave
#print axioms CodexBAvocetasCadaTablaPermiteRecuperarSuClave.tres_quintos
#print axioms CodexBAvocetasCadaTablaPermiteRecuperarSuClave.antes
#print axioms CodexBAvocetasCadaTablaPermiteRecuperarSuClave.regresa
#print axioms CodexBAvocetasCadaTablaPermiteRecuperarSuClave.exacta
#print axioms CodexBAvocetasCadaTablaPermiteRecuperarSuClave.cuenta_tablas
