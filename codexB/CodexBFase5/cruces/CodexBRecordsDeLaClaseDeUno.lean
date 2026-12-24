import CodexBLosTresAumentosDeLaMarca

/- Codex B · R585. Hay récords arbitrariamente grandes de la marca en las unidades que llegan a uno. Todo récord es impar. -/
namespace CodexBRecordsDeLaClaseDeUno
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Unidad (x : ℕ) := x%3≠0 ∧ LlegaA1 x
def Record (n : ℕ) := Unidad n ∧ ∀ x<n, Unidad x → marca x<marca n

theorem cinco : LlegaA1 (vert 2) := by
  exact (llega_a_1_iff _).mpr ((shortcut ..).mpr ⟨4,0,by decide +kernel⟩)

theorem crece (k : ℕ) :
    ∃ v>1, LlegaA1 (vert v) ∧ marca (vert 2)+k≤marca (vert v) := by
  induction k with
  | zero => exact ⟨2,by decide,cinco,by simp⟩
  | succ k ih =>
    obtain ⟨v,h,t,c⟩ := ih
    have r := aumenta h t
    exact ⟨retorna v,grande h,(peso_real h t).1,by omega⟩

theorem ilimitada (B : ℤ) : ∃ x, Unidad x ∧ B<marca x := by
  obtain ⟨v,t,h,l⟩ := crece (B-marca (vert 2)+1).toNat
  exact ⟨vert v,⟨by unfold vert;omega,h⟩,by omega⟩

theorem minimo (B : ℤ) : ∃ n, Record n ∧ B<marca n := by
  classical
  have f := ilimitada B
  have g := Nat.find_spec f
  refine ⟨Nat.find f,⟨g.1,fun x l u=>?_⟩,g.2⟩
  have e : ¬B<marca x := fun h=>Nat.find_min f l ⟨u,h⟩
  exact lt_of_le_of_lt (le_of_not_gt e) g.2

theorem lejos (N : ℕ) : ∃ n>N, Record n := by
  let B := (range (N+1)).sup (fun i=>(marca i).toNat)
  obtain ⟨n,h,g⟩ := minimo (B:ℤ)
  refine ⟨n,?_,h⟩
  by_contra! f
  have t : (marca n).toNat≤B :=
    le_sup (f:=fun i=>(marca i).toNat) (mem_range.mpr (by omega : n<N+1))
  omega

theorem natural (t : Record n) : 0<n := by have := t.1.1;omega

theorem paridad (t : Record n) : n%2=1 := by
  have l := natural t
  by_contra h
  have a : n=2*(n/2) := by omega
  have u := t.1.2
  have m := t.1.1
  rw [a] at u
  have g : LlegaA1 (n/2) := (duplica (n/2) 1).mpr u
  have f := t.2 (n/2) (by omega) ⟨by omega,g⟩
  have e := duplica_marca (by omega : 0<n/2) g
  rw [←a] at e
  omega

end CodexBRecordsDeLaClaseDeUno
#print axioms CodexBRecordsDeLaClaseDeUno.cinco
#print axioms CodexBRecordsDeLaClaseDeUno.crece
#print axioms CodexBRecordsDeLaClaseDeUno.ilimitada
#print axioms CodexBRecordsDeLaClaseDeUno.minimo
#print axioms CodexBRecordsDeLaClaseDeUno.lejos
#print axioms CodexBRecordsDeLaClaseDeUno.natural
#print axioms CodexBRecordsDeLaClaseDeUno.paridad
