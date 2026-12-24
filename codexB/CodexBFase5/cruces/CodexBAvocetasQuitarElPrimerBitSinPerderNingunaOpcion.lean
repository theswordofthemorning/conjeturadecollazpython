import CodexBAvocetasLaPresenciaDeUnRestoParLeeElCorteDeCuatroQuintos

/- Codex B · R1817 · Avocetas. Aplicar el atajo a cada resto y reducir el módulo produce exactamente la siguiente tabla un paso más corta. -/
namespace CodexBAvocetasQuitarElPrimerBitSinPerderNingunaOpcion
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

theorem avanza (e : iterar i x≡y [MOD 2^(h+1)]) :
    iterar (i+1) x≡iterar 1 y [MOD 2^h] := by
  apply mismo_resto
  intro j l
  have a := (decide_pesos.mp e) 1 (by omega)
  have b := (decide_pesos.mp e) (1+j) (by omega)
  rw [suma 1,suma 1,a] at b
  have c := suma (i+1) j x
  rw [add_assoc,suma i,suma 1,suma i] at c
  omega

theorem proyecta (s : 0<h) (p y : ℕ) :
    Tabla h (p+1) y ↔ ∃v,Tabla (h+1) p v ∧ iterar 1 v≡y [MOD 2^h] := by
  simp only [Tabla,Admisible,Nat.add_sub_cancel,show h-1+1=h by omega,
    show p+1+1+(h-1)=p+1+h by omega]
  constructor
  · rintro ⟨x,t,u,a⟩
    refine ⟨iterar (p+1) x,⟨x,t,Nat.ModEq.refl _,a⟩,?_⟩
    exact (avanza (h:=h) (Nat.ModEq.refl (iterar (p+1) x))).symm.trans u
  rintro ⟨v,⟨x,t,u,a⟩,e⟩
  exact ⟨x,t,(avanza u).trans e,a⟩

theorem menor (s : 0<h) (c : Tabla (h+1) p=Tabla (h+1) q) :
    Tabla h (p+1)=Tabla h (q+1) := by
  funext y
  exact propext (by rw [proyecta s,proyecta s,c])

end CodexBAvocetasQuitarElPrimerBitSinPerderNingunaOpcion
#print axioms CodexBAvocetasQuitarElPrimerBitSinPerderNingunaOpcion.avanza
#print axioms CodexBAvocetasQuitarElPrimerBitSinPerderNingunaOpcion.proyecta
#print axioms CodexBAvocetasQuitarElPrimerBitSinPerderNingunaOpcion.menor
