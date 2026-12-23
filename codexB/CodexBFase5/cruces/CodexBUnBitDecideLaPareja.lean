import CodexBUnaSolaParejaAdelanta
import CodexBCualquierProgresion

/- Codex B · R279. Fijados los primeros j bits del origen,
   prolongar una pareja i<j una cifra más fija exactamente
   un bit adicional. Se usa paridad sin computar el cociente. -/
namespace CodexBUnBitDecideLaPareja
open Salidas (iterar)
open CodexBDosBloquesDeParidad (criterio)
open CodexBElRelojDeLasParidades (bits paridad)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (Primera)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y t k i j n L m : ℕ}
set_option maxHeartbeats 1300000

def Coincide (x i j n : ℕ) := iterar i x ≡ iterar j x [MOD 2^n]

theorem copia (h : x ≡ y [MOD 2^L]) (a : i≤j) (b : j+n≤L) :
    Coincide x i j n ↔ Coincide y i j n := by
  have v := criterio.mpr h
  unfold Coincide
  rw [←paridad,←paridad]
  unfold CodexBPrimerasPosicionesDeUnTexto.Igual bits
  exact forall_congr' fun r=>forall_congr' fun l=>by
    rw [v (i+r) (by omega),v (j+r) (by omega)]

theorem conserva (h : x ≡ y [MOD 2^L]) (a : Primera x k i j) (b : j+k≤L) :
    Primera y k i j :=
  ⟨a.1,a.2.1,(copia h a.1.le b).mp a.2.2.1,fun r t l e z=>
    a.2.2.2 r t l e ((copia h l.le (by omega : t+k≤L)).mpr z)⟩

theorem separa (h : x ≡ y [MOD 2^L]) (a : Separa x k) (b : k+k≤L) :
    Separa y k := by
  intro r t l p e
  exact a r t l p ((copia h l.le (by omega : t+k≤L)).mpr e)

theorem sigue (l : i<j) (g : Coincide x i j n) (b : x ≡ y [MOD 2^j]) :
    Coincide y i j n ↔ x ≡ y [MOD 2^(j+n)] := by
  constructor
  · intro a
    apply criterio.mp
    intro u t
    induction u using Nat.strong_induction_on with
    | h u ih =>
      by_cases e : u<j
      · exact criterio.mpr b u e
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
      exact ((paridad.mpr g) r (by omega)).symm.trans
        ((ih (i+r) (by omega) (by omega)).trans ((paridad.mpr a) r (by omega)))
  exact fun e=>(copia e l.le le_rfl).mp g

theorem nueva (g : Coincide x i j n) :
    Coincide x i j (n+1) ↔ bits x (i+n)=bits x (j+n) := by
  constructor
  · exact fun a=>paridad.mpr a _ (by omega : n<n+1)
  intro e
  apply paridad.mp
  intro t v
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ v) with u|rfl
  · exact paridad.mpr g t u
  exact e

theorem bifurca (l : i<j) (g : Coincide x i j n)
    (a : x ≡ y [MOD 2^(j+n)]) (b : ¬x ≡ y [MOD 2^(j+n+1)]) :
    Coincide x i j (n+1) ↔ ¬Coincide y i j (n+1) := by
  have v := criterio.mpr a
  have e : bits x (j+n)≠bits y (j+n) := by
    intro p
    apply b
    apply criterio.mp
    intro t w
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ w) with u|rfl
    · exact v t u
    exact p
  rw [nueva g,nueva ((copia a l.le le_rfl).mp g)]
  unfold bits at *
  rw [v (i+n) (by omega)]
  omega

end CodexBUnBitDecideLaPareja
#print axioms CodexBUnBitDecideLaPareja.copia
#print axioms CodexBUnBitDecideLaPareja.conserva
#print axioms CodexBUnBitDecideLaPareja.separa
#print axioms CodexBUnBitDecideLaPareja.sigue
#print axioms CodexBUnBitDecideLaPareja.bifurca

