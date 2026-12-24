import CodexBAvocetasConstruirElDesvioQueComienzaAntes

/- Codex B · R1816 · Avocetas. Para cualquier largo de al menos dos pasos, la existencia de un resto par indica exactamente qué lado de cuatro quintos se ocupa. -/
namespace CodexBAvocetasLaPresenciaDeUnRestoParLeeElCorteDeCuatroQuintos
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

theorem puede_par (l : 0<p) (s : 0<d) (u : fase p≤4/5) :
    ∃x<2^(p+d+2),franja (p+d) x ∧ iterar (p+1) x%2=0 := by
  by_cases a : Pausa p
  · exact breve s a
  by_cases b : Pausa (p+1)
  · exact maxima s b
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have w := pasada a b
  have v := salto a b
  rw [doble w] at v u
  exact extensa (by omega : t+2≤t.succ+d) w (by linarith) (by linarith)

theorem necesita_par (s : 0<d) (v : franja (p+d) x) (f : iterar (p+1) x%2=0) :
    fase p≤4/5 := by
  by_contra! z
  have a : ¬Pausa p := by rw [pausa];linarith
  have b : ¬Pausa (p+1) := by rw [pausa,paso a];linarith
  have h := limite v.1 (by omega : p+1+1<p+d+1+1)
  rw [uno b,partes,f] at h
  have r := partes p x
  have u := uno a
  obtain ⟨j,e,k,_,t⟩ := juntas v (by omega : p+1≤p+d) (by omega) (by omega)
  rw [e,doble k.2.1] at z
  linarith

def par (A : ℕ → Prop) := ∃y,A y ∧ y%2=0

theorem primera_letra (l : 0<p) (w : 2≤h) :
    par (Tabla h p) ↔ fase p≤4/5 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  simp only [par,Tabla,show d.succ-1=d by omega,Admisible,show p+1+d=p+d+1 by omega]
  constructor
  · rintro ⟨y,⟨x,_,e,v⟩,a⟩
    have z : iterar (p+1) x≡y [MOD 2] :=
      e.of_dvd (dvd_pow_self _ (by omega : d+1≠0))
    exact necesita_par (by omega : 0<d) v (Eq.trans z a)
  intro u
  obtain ⟨x,t,v,f⟩ := puede_par l (by omega : 0<d) u
  exact ⟨iterar (p+1) x,⟨x,t,Nat.ModEq.refl _,v⟩,f⟩

end CodexBAvocetasLaPresenciaDeUnRestoParLeeElCorteDeCuatroQuintos
#print axioms CodexBAvocetasLaPresenciaDeUnRestoParLeeElCorteDeCuatroQuintos.puede_par
#print axioms CodexBAvocetasLaPresenciaDeUnRestoParLeeElCorteDeCuatroQuintos.necesita_par
#print axioms CodexBAvocetasLaPresenciaDeUnRestoParLeeElCorteDeCuatroQuintos.primera_letra
