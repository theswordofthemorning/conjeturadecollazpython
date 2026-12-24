import CodexBUnRecordDaUnaUve

/- Codex B · R587. La marca de todo número que llegue a uno en el entorno de cada cociente queda por debajo de un umbral explícito. -/
namespace CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord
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
open CodexBUnRecordDaUnaUve (uve techo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Franja (y j x : ℕ) :=
  12*y≤13*(3^j*x) ∧ 2*(3^j*x)≤3*y ∧ (j=1 → x%3≠0)

theorem uno (t : Record n) (z : 1<n) (e : 2*y=3*n+1) (f : Franja y 1 x)
    (g : LlegaA1 x) : altura x≤altura n := by
  obtain ⟨a,b,h⟩ := f
  rw [pow_one] at a b
  have r := t.2 x (by omega) ⟨h rfl,g⟩
  have c := compara (natural t) (by omega : 0<x) (by decide : 0<6)
    (by omega : 6*n≤13*x) (by decide : 2^0*13^8≤2^9*6^8)
  unfold marca at r
  omega

theorem escala (x k : ℕ) (v : 0<x) :
    Nat.log 2 ((3^k*x)^8)≤Nat.log 2 (x^8)+13*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have s := compara (by positivity : 0<3*(3^k*x)) (by positivity : 0<3^k*x)
      (by decide : 0<1) (by omega : 1*(3*(3^k*x))≤3*(3^k*x))
      (by decide : 2^0*3^8≤2^13*1^8)
    rw [pow_succ' 3 k,mul_assoc]
    omega

theorem tramo (t : Record n) (e : 2*y=3*n+1) (f : Franja y (k+2) x)
    (g : LlegaA1 x) : 9*(altura x-altura n)<13*(k:ℤ)+27 := by
  obtain ⟨a,b,_⟩ := f
  rw [pow_add 3 k 2,mul_comm (3^k),mul_assoc] at a b
  have u : x≤3^k*x := Nat.le_mul_of_pos_left _ (by positivity)
  have l : 0<x := by
    by_contra! z
    rw [show x=0 by omega,mul_zero] at a
    omega
  have q := techo t l (by omega) g
  have c := compara (natural t) (by positivity : 0<3^k*x) (by decide : 0<2)
    (by omega : 2*n≤13*(3^k*x)) (by decide : 2^0*13^8≤2^22*2^8)
  have d := escala x k l
  unfold marca at q
  omega

theorem cota (t : Record n) (h : 1<n) (f : Franja (T n) (k+2) x)
    (g : LlegaA1 x) : 9*(altura x-altura (T n))<13*(k:ℤ)+36 := by
  obtain ⟨e,_,_,b⟩ := uve t h
  have z := tramo t e f g
  omega

theorem estricta (t : Record n) (h : 1<n) (v : 1≤j) (f : Franja (T n) j x)
    (g : LlegaA1 x) : altura x-altura (T n)<2*(j:ℤ) := by
  by_cases r : j=1
  · subst j
    obtain ⟨a,_,_,b⟩ := uve t h
    have z := uno t h a f g
    omega
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
  rw [show j=k+2 by omega] at f
  have z := cota t h f g
  omega

end CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord
#print axioms CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord.uno
#print axioms CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord.escala
#print axioms CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord.tramo
#print axioms CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord.cota
#print axioms CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord.estricta
