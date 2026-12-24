import CodexBLasDosDireccionesDelLimite
import CodexBMenorContraejemplo

/- Codex B · R531. El menor contraejemplo, si existe, es impar, supera tres y está en una única ventana de la forma [2A,4A) con A potencia de dos. -/
namespace CodexBElMenorYLasDosCabeceras
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBMenorContraejemplo (Menor)
open CodexBTodaClaseTieneUnaUveDelOcho (dobla)
open CodexBIdentidad (shortcut)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Banda (n k : ℕ) := 2*2^k≤n ∧ n<4*2^k

theorem menor (g : ¬Collatz) : ∃ n, Menor n := by
  classical
  have f : ∃ n, 0<n ∧ ¬LlegaA1 n := by
    by_contra! e
    exact g e
  exact ⟨Nat.find f,(Nat.find_spec f).1,(Nat.find_spec f).2,
    fun y p e=>Nat.find_min' f ⟨p,e⟩⟩

theorem llegada (g : Identicos x y) : LlegaA1 x ↔ LlegaA1 y := by
  rw [llega_a_1_iff,llega_a_1_iff]
  exact ⟨fun v=>identicos_trans (identicos_symm g) v,fun v=>identicos_trans g v⟩

theorem avanza (x d : ℕ) : LlegaA1 x ↔ LlegaA1 (iterar d x) := llegada (QuinceMenos.adelante d x)

theorem paso_uno (x : ℕ) : LlegaA1 x ↔ LlegaA1 (T x) := by
  simpa only [iterar] using avanza x 1

theorem duplica (x d : ℕ) : LlegaA1 x ↔ LlegaA1 (2^d*x) := llegada (dobla x d)

theorem anteriores (t : Menor n) (v : 0<x) (h : x<n) : LlegaA1 x := by
  by_contra w
  exact h.not_ge (t.2.2 x v w)

theorem pequeno (l : 0<x) (u : x≤3) : LlegaA1 x := by
  apply (llega_a_1_iff _).mpr
  apply (shortcut ..).mpr
  interval_cases x
  · exact ⟨0,0,rfl⟩
  · exact ⟨1,0,by decide +kernel⟩
  exact ⟨5,0,by decide +kernel⟩

theorem grande (t : Menor n) : 3<n := by
  by_contra! v
  exact t.2.1 (pequeno t.1 v)

theorem impar (t : Menor n) : n%2=1 := by
  have u := grande t
  by_contra h
  have v : T n=n/2 := by rw [T,ite_eq_left (by omega)]
  exact t.2.1 ((paso_uno _).mpr (anteriores t (by omega) (by omega)))

theorem banda (t : Menor n) : ∃ k, Banda n k := by
  have h := grande t
  have u := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤n)
  obtain ⟨k,v⟩ := Nat.exists_eq_add_of_le u
  rw [add_comm] at v
  have g := (Nat.log_eq_iff (.inl (by omega))).mp v
  rw [pow_succ,pow_succ] at g
  exact ⟨k,by unfold Banda;omega⟩

theorem indice (g : Banda n k) : Nat.log 2 n=k+1 := by
  apply (Nat.log_eq_iff (.inl (by omega))).mpr
  unfold Banda at g
  rw [pow_succ,pow_succ]
  omega

end CodexBElMenorYLasDosCabeceras
#print axioms CodexBElMenorYLasDosCabeceras.menor
#print axioms CodexBElMenorYLasDosCabeceras.llegada
#print axioms CodexBElMenorYLasDosCabeceras.avanza
#print axioms CodexBElMenorYLasDosCabeceras.paso_uno
#print axioms CodexBElMenorYLasDosCabeceras.duplica
#print axioms CodexBElMenorYLasDosCabeceras.anteriores
#print axioms CodexBElMenorYLasDosCabeceras.pequeno
#print axioms CodexBElMenorYLasDosCabeceras.grande
#print axioms CodexBElMenorYLasDosCabeceras.impar
#print axioms CodexBElMenorYLasDosCabeceras.banda
#print axioms CodexBElMenorYLasDosCabeceras.indice
