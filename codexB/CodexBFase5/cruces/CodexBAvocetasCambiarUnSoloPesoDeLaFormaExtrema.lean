import CodexBAvocetasUnaPalabraParaCadaListaDePesos

/- Codex B · R1636 · Avocetas. Para una doble pausa se puede cambiar sólo el peso de la fecha siguiente. Al llegar al fin del plazo el cambio reduce la última entrada impar. -/
namespace CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema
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
open CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa (prolonga existe_segunda una_clase distintas dos_lados)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno cantidad separadas tres no_juntas aparece retorno)
open CodexBAvocetasDosPausasSeparadasPorDos (Doble dobles triple valor cuantos)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)

def perfil (d t i : ℕ) :=
  if i≤d then minimo i+(if i=t+1 then 1 else 0)
  else minimo d+(if t=d then 0 else 1)

def Cambio (d t n : ℕ) := ∀i≤d+1,peso i n=perfil d t i

theorem admite (_l : t≤d) (g : Pausa t) : Posible (perfil d t) (d+1) := by
  refine ⟨?_,?_⟩
  · simp [perfil,show minimo 0=0 by decide +kernel]
  intro i u
  have b := siguiente i
  have p : minimo (t+1)=minimo t := g
  rcases lt_or_eq_of_le (show i≤d by omega) with e|e
  · rw [perfil,perfil,ite_eq_left e.le,ite_eq_left (show i+1≤d by omega)]
    by_cases a : i=t
    · subst i
      simp [p]
    by_cases z : i=t+1
    · subst i
      have y := uno (no_juntas g)
      simp [y]
    rw [ite_eq_right z,ite_eq_right (show i+1≠t+1 by omega)]
    simpa using b
  subst i
  rw [perfil,perfil,ite_eq_left le_rfl,ite_eq_right (show ¬d+1≤d by omega)]
  split_ifs <;> omega

theorem hay_cambio (l : t≤d) (g : Pausa t) : ∃n<2^(d+1),Cambio d t n :=
  realiza (admite l g)

theorem unica_clase (a₁ : Cambio d t a) : Cambio d t b ↔ a≡b [MOD 2^(d+1)] :=
  ⟨fun b₁=>mismo_resto fun i p=>(a₁ i p).trans (b₁ i p).symm,
   fun e i p=>((iguales e p).1).symm.trans (a₁ i p)⟩

theorem prefijo (g : Cambio d t n) (l : i≤d) :
    peso i n=minimo i+(if i=t+1 then 1 else 0) := by
  rw [g i (by omega),perfil,ite_eq_left l]

theorem fin (g : Cambio d t n) : peso (d+1) n=minimo d+(if t=d then 0 else 1) := by
  rw [g (d+1) le_rfl,perfil,ite_eq_right (by omega)]

theorem valida (g : Cambio d t n) : Previa (d+1) n := by
  intro i l
  rw [prefijo g (by omega)]
  exact (piso i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))

end CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema
#print axioms CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema.admite
#print axioms CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema.hay_cambio
#print axioms CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema.unica_clase
#print axioms CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema.prefijo
#print axioms CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema.fin
#print axioms CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema.valida
