import CodexBRecordsDeLaClaseDeUno

/- Codex B · R586. En el primer paso de un récord grande hay una primera V auténtica. También se controlan los múltiplos de tres por debajo de la mitad. -/
namespace CodexBUnRecordDaUnaUve
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBIdentidad (shortcut)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBElMargenQueSeMantieneAlDuplicar (Cerca)
open CodexBTodaEntradaAUnaEsUnaUveReal (genuina)
open CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala (Viva)
open CodexBElSaldoDeImparesAlLlegarAUno (altura valor saldo traza cruce)
open CodexBUnaMarcaQueBajaAlDuplicar (marca dos impar reloj duplica_marca)
open CodexBUnTritoEsUnCaminoReal (vert retorna recorre)
open CodexBLosTresAumentosDeLaMarca (compara grande positivo aumenta peso_real)
open CodexBRecordsDeLaClaseDeUno (Unidad Record lejos natural paridad)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem formula (h : x%2=1) : 2*T x=3*x+1 ∧ T x%3≠0 := by
  unfold T
  split <;> omega

theorem uve (t : Record n) (h : 1<n) :
    2*T n=3*n+1 ∧ Viva (T n) ∧ LlegaA1 (T n) ∧ altura (T n)=altura n-1 := by
  obtain ⟨a,b⟩ := impar t.1.2 (paridad t)
  have e := (formula (paridad t)).1
  have g : DosRamas (T n) := by
    have u := t.1.1
    unfold DosRamas
    omega
  exact ⟨e,genuina (by omega) g (identicos_symm ((llega_a_1_iff _).mp a)),a,b⟩

theorem pierde (h : x%2=1) (v : LlegaA1 x) :
    Unidad (T x) ∧ marca x≤marca (T x)+5 := by
  obtain ⟨e,g⟩ := formula h
  obtain ⟨a,b⟩ := impar v h
  have t := compara (by omega : 0<x) (by omega : 0<T x) (by decide : 0<3)
    (by omega : 3*x≤2*T x) (by decide : 2^4*2^8≤2^0*3^8)
  exact ⟨⟨g,a⟩,by unfold marca;omega⟩

theorem alcanza_unidad {x : ℕ} (l : 0<x) (v : LlegaA1 x) :
    ∃ z≤2*x, Unidad z ∧ marca x≤marca z+5 := by
  by_cases h : x%2=1
  · have g := (formula h).1
    exact ⟨T x,by omega,pierde h v⟩
  have e : x=2*(x/2) := by omega
  have u : LlegaA1 (x/2) := (duplica _ 1).mpr (by simpa only [pow_one,←e] using v)
  have b := duplica_marca (by omega : 0<x/2) u
  rw [←e] at b
  obtain ⟨z,c,f,g⟩ := alcanza_unidad (by omega : 0<x/2) u
  exact ⟨z,by omega,f,by omega⟩
termination_by x
decreasing_by omega

theorem techo (t : Record n) (l : 0<x) (b : 2*x<n) (v : LlegaA1 x) :
    marca x<marca n+5 := by
  obtain ⟨z,q,h,a⟩ := alcanza_unidad l v
  have e := t.2 z (by omega) h
  omega

end CodexBUnRecordDaUnaUve
#print axioms CodexBUnRecordDaUnaUve.formula
#print axioms CodexBUnRecordDaUnaUve.uve
#print axioms CodexBUnRecordDaUnaUve.pierde
#print axioms CodexBUnRecordDaUnaUve.alcanza_unidad
#print axioms CodexBUnRecordDaUnaUve.techo
