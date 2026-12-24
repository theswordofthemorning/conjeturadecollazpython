import CodexBAvocetasLaUnicaExcepcionQueVieneDelPasoAnterior

/- Codex B · R1811 · Avocetas. Cada clave de h letras determina todos los restos de largo h a dos novenos, incluso cuando el exceso viene del paso anterior. -/
namespace CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla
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
open CodexBAvocetasDesplazarElUnicoTramoDeExceso (fiel cabe_corto cabe_largo solo doble_exceso)
open CodexBAvocetasLaLecturaConservaLaPerdidaAdmisible (transporta repetir)
open CodexBAvocetasLaUnicaExcepcionQueVieneDelPasoAnterior (juntas pasada alterna empata)

def Tabla (h p y : ℕ) := Admisible (p+1) (h-1) y (2/9)

theorem acepta (l : 0<p) (r : 0<q) (s : 0<d) (c : Clave (d+1) p q)
    (w : Tabla (d+1) p y) : Tabla (d+1) q y := by
  simp only [Tabla,Nat.add_sub_cancel,Admisible,show p+1+d=p+d+1 by omega,
    show q+1+d=q+d+1 by omega] at w ⊢
  obtain ⟨x,_,g,v⟩ := w
  change franja (p+d) x at v
  by_cases u : ∃j,p≤j ∧ j≤p+1 ∧ peso j x=minimo j
  · obtain ⟨j,a,b,t⟩ := u
    obtain ⟨z,f,e,k⟩ := empata v a b t
    obtain ⟨w,h,m,n⟩ := repetir (inicio c) f e
    exact ⟨w,h,(n 1 (d+1) (by omega)).trans (k.trans g),m⟩
  have a : peso p x≠minimo p := fun e=>u ⟨p,le_rfl,by omega,e⟩
  have b : peso (p+1) x≠minimo (p+1) := fun e=>u ⟨p+1,by omega,le_rfl,e⟩
  obtain ⟨j,rfl,f,h,_⟩ := juntas v (by omega) a b
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.ne'
  have e : Lectura (d+1) j k := ⟨iff_of_true f.2.1 (alterna c s f.2.1 h),c⟩
  have t : Ras j x := fun i l=>f.2.2.2.2 i (by omega) (by omega) (by omega)
  rw [show j+1+d=j+(d+1) by omega] at v
  obtain ⟨w,z,m,n⟩ := repetir e t v
  rw [show k.succ+d=k+(d+1) by omega]
  exact ⟨w,z,(n 2 (d+1) (by omega)).trans g,m⟩

theorem misma (l : 0<p) (r : 0<q) (s : 2≤h) (c : Clave h p q) :
    Tabla h p=Tabla h q := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  funext y
  exact propext ⟨acepta l r (by omega) c,acepta r l (by omega) (acuerdan.mpr (acuerdan.mp c).symm)⟩

end CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla
#print axioms CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla.acepta
#print axioms CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla.misma
