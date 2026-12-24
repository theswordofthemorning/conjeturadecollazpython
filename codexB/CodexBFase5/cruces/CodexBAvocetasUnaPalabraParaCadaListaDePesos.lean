import CodexBAvocetasDosPausasSeparadasPorDos

/- Codex B · R1635 · Avocetas. El acceso por los pesos de prefijo permite cambiar un paso final o intercambiar dos paridades sin rehacer las demás. -/
namespace CodexBAvocetasUnaPalabraParaCadaListaDePesos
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

def Posible (f : ℕ → ℕ) (d : ℕ) :=
  f 0=0 ∧ ∀i<d,f i≤f (i+1) ∧ f (i+1)≤f i+1

theorem realiza {f : ℕ → ℕ} (h : Posible f d) :
    ∃n<2^d,∀i≤d,peso i n=f i := by
  induction d with
  | zero =>
    refine ⟨0,by decide,fun j t=>?_⟩
    rw [show j=0 by omega,h.1]
    simp [peso]
  | succ d ih =>
    obtain ⟨n,_,v⟩ := ih ⟨h.1,fun i t=>h.2 i (by omega)⟩
    obtain ⟨p,q⟩ := h.2 d (by omega)
    let b := f (d+1)-f d
    refine ⟨junta d 1 n b,(arma ..).1,?_⟩
    intro i l
    rcases le_or_gt i d with t|t
    · exact (inicial t ..).trans (v i t)
    rw [show i=d+1 by omega,conjunto,una (by unfold b;omega),v d le_rfl]
    exact Nat.add_sub_of_le p

theorem mismo_resto (t : ∀i≤d,peso i a=peso i b) : a≡b [MOD 2^d] := by
  have v (i : ℕ) (u : i≤d) : inversa i a=inversa i b := by rw [inversa,inversa,t i u]
  have e := suma d a
  rw [v d le_rfl,sum_congr rfl (fun _ h=>v _ (mem_range.mp h).le)] at e
  exact unico (t _ le_rfl) (by linarith only [e,suma d b])

theorem decide_pesos : a≡b [MOD 2^d] ↔ ∀i≤d,peso i a=peso i b :=
  ⟨fun t _ l=>(iguales t l).1,mismo_resto⟩

end CodexBAvocetasUnaPalabraParaCadaListaDePesos
#print axioms CodexBAvocetasUnaPalabraParaCadaListaDePesos.realiza
#print axioms CodexBAvocetasUnaPalabraParaCadaListaDePesos.mismo_resto
#print axioms CodexBAvocetasUnaPalabraParaCadaListaDePesos.decide_pesos
