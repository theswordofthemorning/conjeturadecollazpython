import CodexBAvocetasDesplazarElUnicoTramoDeExceso

/- Codex B · R1809 · Avocetas. Bajo la misma lectura, una cola que empieza al ras se copia preservando la admisión a dos novenos. -/
namespace CodexBAvocetasLaLecturaConservaLaPerdidaAdmisible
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

theorem transporta (c : Lectura d p q) (a : Alineados d p q x y) (v : franja (p+d) x) :
    franja (q+d) y := by
  have m := letra_igual a (show d≤d+1 by omega)
  have n := letra_igual a (show d+1≤d+1 by omega)
  have e := diferencia c a (show d+1≤d+1 by omega)
  rw [←add_assoc p,←add_assoc q] at n e
  have u : Previa (p+d+2) x := v.1
  apply (respuesta (requisitos c a u)).mpr
  rcases (respuesta u).mp v with ⟨w,z⟩|⟨t,w,z⟩|⟨t,w,l,r,b,g⟩
  · exact Or.inl ⟨fiel c a w,by rwa [←m,←n]⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (cabe_corto a.1 w)
    refine Or.inr (Or.inl ⟨q+j,solo c a w,?_⟩)
    rcases z with h|⟨t,f,s⟩
    · exact Or.inl (n.symm.trans h)
    exact Or.inr ⟨by omega,by omega,(quintos c (by omega : j<d) w.2.1).mp s⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (cabe_largo a.1 w)
  have h : j+2≤d := by have k := w.1;omega
  exact Or.inr (Or.inr ⟨q+j,doble_exceso c a w,(octavos c h w.2.1).mp l,
    (quintos c (by omega : j<d) w.2.1).mp r,by omega,n.symm.trans g⟩)

theorem repetir (c : Lectura d p q) (w : Ras p x) (v : franja (p+d) x) :
    ∃y<2^(q+d+2),franja (q+d) y ∧
      ∀j h,j+h≤d+2 → iterar (q+j) y≡iterar (p+j) x [MOD 2^h] := by
  obtain ⟨z,_,b⟩ := existe q
  have a := alinea w b d
  refine ⟨junta q (d+2) z (iterar p x),?_,transporta c a v,fun _ _=>mismos_restos a⟩
  rw [add_assoc]
  exact (arma ..).1

end CodexBAvocetasLaLecturaConservaLaPerdidaAdmisible
#print axioms CodexBAvocetasLaLecturaConservaLaPerdidaAdmisible.transporta
#print axioms CodexBAvocetasLaLecturaConservaLaPerdidaAdmisible.repetir
