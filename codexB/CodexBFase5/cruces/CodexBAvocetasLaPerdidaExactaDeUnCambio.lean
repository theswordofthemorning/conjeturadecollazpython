import CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema

/- Codex B · R1637 · Avocetas. Un intercambio de dos paridades vecinas o la sustitución de la última entrada impar pierde exactamente un tercio del inverso anterior. -/
namespace CodexBAvocetasLaPerdidaExactaDeUnCambio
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

def diferencia (i a b : ℕ) := inversa i a-inversa i b

theorem todas (d a b : ℕ) :
    4*(coste d a-coste d b)=
      (∑i ∈ range d,diferencia i a b)-diferencia d a b := by
  unfold diferencia
  rw [sum_sub_distrib]
  linarith only [suma d a,suma d b]

theorem salto (h : Ras d a) (p : Pausa t) (l : t<d)
    (w : peso (t+1) b=minimo (t+1)+1) :
    diferencia (t+1) a b=4*inversa t a/3 := by
  rw [diferencia,inversa,inversa,inversa,h (t+1) (by omega),w,p,h t l.le,pow_succ,pow_succ]
  ring

theorem interior (h : Extrema d a) (p : Pausa t) (l : t<d) (g : Cambio d t b) :
    coste (d+1) a-coste (d+1) b=inversa t a/3 := by
  have f : peso (d+1) a=peso (d+1) b := by
    rw [partes,h.1 _ le_rfl,h.2,fin g,ite_eq_right l.ne]
  have u : diferencia (d+1) a b=0 := by rw [diferencia,inversa,inversa,f,sub_self]
  have w : peso (t+1) b=minimo (t+1)+1 := by
    rw [prefijo g (by omega),ite_eq_left rfl]
  have c := todas (d+1) a b
  rw [u,sub_zero,sum_eq_single_of_mem (t+1) (mem_range.mpr (by omega)),
    salto h.1 p l w] at c
  · linarith only [c]
  intro i hi e
  have v : i≤d := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [diferencia,inversa,inversa,h.1 i v,prefijo g v,ite_eq_right e,add_zero,sub_self]

theorem borde (h : Extrema d a) (g : Cambio d d b) :
    coste (d+1) a-coste (d+1) b=inversa d a/3 := by
  have u : Ras d b := by
    intro i z
    rw [prefijo g z,ite_eq_right (by omega),add_zero]
  have p := fin g
  rw [partes,u d le_rfl,ite_eq_left rfl] at p
  rw [(impar h.2).1,(par (show iterar d b%2=0 by omega)).1,(mismo h.1 u).2]
  ring

theorem exacta (h : Extrema d a) (p : Pausa t) (l : t≤d) (g : Cambio d t b) :
    coste (d+1) a-coste (d+1) b=inversa t a/3 := by
  rcases lt_or_eq_of_le l with z|rfl
  · exact interior h p z g
  exact borde h g

end CodexBAvocetasLaPerdidaExactaDeUnCambio
#print axioms CodexBAvocetasLaPerdidaExactaDeUnCambio.todas
#print axioms CodexBAvocetasLaPerdidaExactaDeUnCambio.salto
#print axioms CodexBAvocetasLaPerdidaExactaDeUnCambio.interior
#print axioms CodexBAvocetasLaPerdidaExactaDeUnCambio.borde
#print axioms CodexBAvocetasLaPerdidaExactaDeUnCambio.exacta
