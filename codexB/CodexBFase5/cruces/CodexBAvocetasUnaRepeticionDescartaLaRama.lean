import CodexBAvocetasElIndiceQueNuncaSeDescarta

/- Codex B · R1359 · Avocetas. Una repetición positiva permite volver al mismo punto con un multiplicador estrictamente menor. -/
namespace CodexBAvocetasUnaRepeticionDescartaLaRama
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (arbol caracteriza)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasSetentaYNueveParaLosReciprocos (total)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans)
open CodexBIdentidad (shortcut)
open Finset Filter Topology
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaCoordenadaDeCadaVisita (escala normal positiva inicio cociente cola base sube)
open CodexBAvocetasElProductoNormalizadoDePerdices (cota)
open CodexBAvocetasLaCoordenadaLimiteDeUnaFuga (punto limite cotas positivo)
open CodexBAvocetasCompararDosCoordenadasPorUnaLlegada (hereda misma compara)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza refl misma_clase encadena positiva_x limite_x)
open CodexBAvocetasElMenorPuntoDisponible (Minimo candidato elige acotado)
open CodexBAvocetasElIndiceQueNuncaSeDescarta (Permanente permanece extrae)

theorem vuelta (p : 0<x) (h : iterar b x=x) (a : 0<b) :
    3^peso b x<2^b := by
  have v := identidad b x
  rw [h] at v
  have r : 3^peso b x≤2^b :=
    Nat.le_of_mul_le_mul_right ((Nat.le_add_right ..).trans_eq v.symm) p
  refine lt_of_le_of_ne r ?_
  intro e
  rcases Nat.eq_zero_or_pos (peso b x) with t|t
  · rw [t,pow_zero] at e
    have c := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤b from a)
    omega
  obtain ⟨j,m⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  rw [m,pow_succ'] at e
  exact CodexBAvocetasUnMaximoSinEmpates.unidad b (Nat.mod_eq_zero_of_dvd ⟨_,e.symm⟩)

theorem pierde (p : 0<n) (l : i<j) (h : iterar i n=iterar j n) :
    ¬Domina j n := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l.le
  have t := h.symm
  rw [sumar] at t
  have q := vuelta (BasesPadres.positivo i n p) t (by omega)
  intro v
  have c := v _ l.le _ h
  rw [pow_add,suma,pow_add] at c
  have g : 2^b*(2^i*3^peso i n)≤3^peso b (iterar i n)*(2^i*3^peso i n) := by
    convert c using 1 <;> ring
  exact q.not_ge (Nat.le_of_mul_le_mul_right g (by positivity))

theorem libre (p : 0<n) (h : ∀d,Domina d n) : Libre n := by
  intro i j t
  rcases lt_trichotomy i j with a|a|a
  · exact absurd (h j) (pierde p a t)
  · exact a
  exact absurd (h i) (pierde p a t.symm)

theorem inyectiva (p : 0<n) (h : Permanente n) : Libre n :=
  libre p fun d=>(h d).1

end CodexBAvocetasUnaRepeticionDescartaLaRama
#print axioms CodexBAvocetasUnaRepeticionDescartaLaRama.vuelta
#print axioms CodexBAvocetasUnaRepeticionDescartaLaRama.pierde
#print axioms CodexBAvocetasUnaRepeticionDescartaLaRama.libre
#print axioms CodexBAvocetasUnaRepeticionDescartaLaRama.inyectiva
