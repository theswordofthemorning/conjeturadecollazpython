import CodexBAvocetasLosDosRestosDeLaParteSuperior

/- Codex B · R1632 · Avocetas. La forma secundaria aparece en cada pausa y es una única clase de restos, distinta de la máxima. Su pérdida queda estrictamente entre un veintisieteavo y un dieciochoavo. -/
namespace CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLasDosDistanciasAlMayorInverso (arriba abajo posterior anterior)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial conjunto)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasSepararDosPalabrasDeParidades (cancela)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente una existe)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina final_impar final_cualquiera domina_coste)
open CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo (pesos unico clase traslada)
open CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo (defectos abajo_min un_tercio resta total)
open CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo (balance precio lejos)
open CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas (hasta separacion)
open CodexBAvocetasElCosteDeLasCuatroTerminaciones (mismo par impar dos_pares par_impar impar_par dos_impares)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa Segunda intervalo bit ultimo)
open CodexBAvocetasLosDosRestosDeLaParteSuperior (Cerca cerca forma brecha previa_segunda caracterizacion)

theorem prolonga (j n u : ℕ) (l : u≤1) :
    ∃x<2^(j+1),x≡n [MOD 2^j] ∧ iterar j x%2=u := by
  obtain ⟨t,v,f⟩ := arma j 1 n u
  exact ⟨_,t,v,by simpa [Nat.mod_eq_of_lt (show u<2 by omega)] using f⟩

theorem existe_segunda (t : Pausa j) : ∃b<2^(j+2),Segunda j b := by
  obtain ⟨n,_,h⟩ := hay j
  obtain ⟨b,l,e,f⟩ := prolonga (j+1) n 1 le_rfl
  have c := traslada h e.symm
  exact ⟨b,l,t,c.1,c.2,f⟩

theorem una_clase (g : Segunda j a) : Segunda j b ↔ a≡b [MOD 2^(j+2)] := by
  constructor
  · intro t
    obtain ⟨u,v⟩ := mismo g.2.1 t.2.1
    refine unico ?_ ?_
    · rw [partes,partes j,partes (j+1) b,partes j b,g.2.2.1,g.2.2.2,
        t.2.2.1,t.2.2.2,g.2.1 _ le_rfl,t.2.1 _ le_rfl]
    rw [dos_impares g.2.2.1 g.2.2.2,dos_impares t.2.2.1 t.2.2.2,u,v]
  intro e
  have q : Extrema j b := traslada (a:=a) (d:=j) ⟨g.2.1,g.2.2.1⟩
    (Nat.ModEq.of_dvd (pow_dvd_pow _ (by omega)) e)
  have h := (iguales e le_rfl).1
  rw [partes (j+1) a,partes (j+1) b,(iguales e (show j+1≤j+2 by omega)).1,g.2.2.2] at h
  exact ⟨g.1,q.1,q.2,by omega⟩

theorem distintas (h : Extrema (j+1) a) (v : Segunda j b) : ¬a≡b [MOD 2^(j+1)] := by
  intro e
  have c := (iguales e le_rfl).1
  rw [partes,partes,(iguales e (show j≤j+1 by omega)).1,(bit h.1).mpr v.1,v.2.2.1] at c
  omega

theorem dos_lados (h : Extrema (j+1) a) (v : Segunda j b) :
    1<27*(coste (j+2) a-coste (j+2) b) ∧ 18*(coste (j+2) a-coste (j+2) b)<1 := by
  rw [brecha h v]
  obtain ⟨t,u⟩ := intervalo (ultimo h) v.1
  constructor <;> linarith only [t,u]

end CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa
#print axioms CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa.prolonga
#print axioms CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa.existe_segunda
#print axioms CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa.una_clase
#print axioms CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa.distintas
#print axioms CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa.dos_lados
