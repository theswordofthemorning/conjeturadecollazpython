import CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco

/- Codex B · R1631 · Avocetas. A menos de un dieciochoavo del máximo, el prefijo previo a los dos últimos pasos queda fijado y el último es impar. Se distinguen una o dos clases. -/
namespace CodexBAvocetasLosDosRestosDeLaParteSuperior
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

def Cerca (j a b : ℕ) := Previa (j+2) b ∧ 18*(coste (j+2) a-coste (j+2) b)<1

theorem cerca (h : Extrema (j+1) a) (v : Cerca j a b) : Ras j b := by
  have u := (precio h v.1).trans_lt v.2
  have c : (defectos (j+1) b).card<1 := by exact_mod_cast u
  exact fun i t=>hasta v.1 (by omega) (by omega)

theorem final (h : Extrema (j+1) a) (v : Cerca j a b) : iterar (j+1) b%2=1 := by
  rcases Nat.mod_two_eq_zero_or_one (iterar (j+1) b) with e|e
  · have p := balance h v.1
    rw [(par e).2] at p
    have u := v.2
    linarith only [u,p,un_tercio h.1 le_rfl,un_tercio (cerca h v) le_rfl,
      final_cualquiera j b,Nat.cast_nonneg (α:=ℚ) (defectos (j+1) b).card]
  exact e

theorem forma (h : Extrema (j+1) a) (v : Cerca j a b) :
    Extrema (j+1) b ∨ Segunda j b := by
  have c := cerca h v
  have f := final h v
  rcases eq_or_lt_of_le (limite v.1 (show j+1<j+2 by omega)) with e|e
  · left
    refine ⟨?_,f⟩
    intro i t
    rcases le_or_gt i j with l|l
    · exact c i l
    rwa [show i=j+1 by omega,eq_comm]
  have t := partes j b
  rw [c _ le_rfl] at t
  have g := (siguiente j).1
  have l := Nat.mod_lt (iterar j b) (by decide : 0<2)
  exact .inr ⟨(by unfold Pausa;omega),c,by omega,f⟩

theorem brecha (h : Extrema (j+1) a) (b₁ : Segunda j b) :
    coste (j+2) a-coste (j+2) b=inversa j a/9 := by
  obtain ⟨u,w⟩ := mismo (ultimo h) b₁.2.1
  rw [par_impar ((bit h.1).mpr b₁.1) h.2,dos_impares b₁.2.2.1 b₁.2.2.2,u,w]
  ring

theorem previa_segunda (g : Segunda j b) : Previa (j+2) b := by
  intro i t
  rcases le_or_gt i j with l|l
  · exact previa g.2.1 i (by omega)
  rw [show i=j+1 by omega,partes,g.2.1 j le_rfl,g.2.2.1]
  exact (piso _).trans (Nat.pow_le_pow_right (by decide) (siguiente j).2)

theorem caracterizacion (h : Extrema (j+1) a) :
    Cerca j a b ↔ Extrema (j+1) b ∨ Segunda j b := by
  refine ⟨forma h,?_⟩
  rintro (v|v)
  · exact ⟨previa v.1,by linarith only [domina_coste v (previa h.1)]⟩
  refine ⟨previa_segunda v,?_⟩
  rw [brecha h v]
  linarith only [(intervalo (ultimo h) v.1).2]

end CodexBAvocetasLosDosRestosDeLaParteSuperior
#print axioms CodexBAvocetasLosDosRestosDeLaParteSuperior.cerca
#print axioms CodexBAvocetasLosDosRestosDeLaParteSuperior.final
#print axioms CodexBAvocetasLosDosRestosDeLaParteSuperior.forma
#print axioms CodexBAvocetasLosDosRestosDeLaParteSuperior.brecha
#print axioms CodexBAvocetasLosDosRestosDeLaParteSuperior.previa_segunda
#print axioms CodexBAvocetasLosDosRestosDeLaParteSuperior.caracterizacion
