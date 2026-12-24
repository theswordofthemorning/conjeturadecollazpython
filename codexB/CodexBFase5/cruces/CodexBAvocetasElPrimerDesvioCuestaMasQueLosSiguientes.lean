import CodexBAvocetasLaPerdidaExactaDeUnCambio

/- Codex B · R1638 · Avocetas. El primer peso excesivo sólo puede seguir a una pausa. Si ocurre antes de los dos últimos pasos, pierde más de un noveno por sí solo. -/
namespace CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes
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
open CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema (perfil Cambio admite hay_cambio unica_clase prefijo fin valida)
open CodexBAvocetasLaPerdidaExactaDeUnCambio (diferencia todas salto interior borde exacta)

def Octavo (d a b : ℕ) := Previa (d+1) b ∧ 8*(coste (d+1) a-coste (d+1) b)<1

theorem empieza (v : Previa (d+1) b) (u : ¬Ras d b) :
    ∃t<d,Ras t b ∧ Pausa t ∧ peso (t+1) b=minimo (t+1)+1 := by
  classical
  have l : ∃i,i≤d ∧ peso i b≠minimo i := by
    simpa [Ras] using u
  suffices h : ∀i,i≤d ∧ peso i b≠minimo i →
      (∀j< i,¬(j≤d ∧ peso j b≠minimo j)) →
      ∃t<d,Ras t b ∧ Pausa t ∧ peso (t+1) b=minimo (t+1)+1 from
    h _ (Nat.find_spec l) (fun _ t=>Nat.find_min l t)
  rintro (_|t) ⟨g,w⟩ r
  · simp [peso,minimo] at w
  have q : Ras t b := by
    intro j a
    exact Classical.byContradiction fun y=>r j (by omega) ⟨by omega,y⟩
  have p := partes t b
  rw [q t le_rfl] at p
  have a := Nat.mod_lt (iterar t b) (by decide : 0<2)
  have c := limite v (show t+1<d+1 by omega)
  have y := (siguiente t).1
  exact ⟨t,g,q,by unfold Pausa;omega,by omega⟩

theorem positiva_dif (h : Ras d a) (v : Previa (d+1) b) (u : i≤d) :
    0≤diferencia i a b := sub_nonneg.mpr (domina h v u)

theorem pesa (h : Ras d a) (p : Pausa t) (l : t<d)
    (w : peso (t+1) b=minimo (t+1)+1) : 4<9*diferencia (t+1) a b := by
  rw [salto h p l w]
  have g : Ras t a := fun i u=>h i (by omega)
  linarith only [(intervalo g p).1]

theorem desglose (h : Extrema d a) (b : ℕ) :
    12*(coste (d+1) a-coste (d+1) b)=
      3*(∑i ∈ range d,diferencia i a b)+diferencia d a b+
        (3*inversa (d+1) b-2*inversa d b) := by
  have u := todas (d+1) a b
  rw [sum_range_succ] at u
  unfold diferencia at u ⊢
  linarith only [u,final_impar h.2]

end CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes
#print axioms CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes.empieza
#print axioms CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes.positiva_dif
#print axioms CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes.pesa
#print axioms CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes.desglose
