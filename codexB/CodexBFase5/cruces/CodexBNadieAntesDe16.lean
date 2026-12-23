import CodexBRedReducida45

/- Codex B · Control independiente de la franja anterior a la fecha
   16 para el primer punto de la clase excepcional. -/
namespace CodexBNadieAntesDe16
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero)
open CodexBSemillaLigera (tabla tabla_ok)
open CodexBMapaDeBits (cubreLista)
open CodexBDosRelevos (Z)
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000

def fuera : ℕ → ℕ → Bool
| 0,x => !tabla.testBit (x%589824)
| d+1,x => !tabla.testBit (x%589824) && fuera d (2*x) &&
    (x%3 != 2 || fuera d ((2*x-1)/3))

theorem controlZ : fuera 15 (Z 0)=true := by decide +kernel

attribute [local irreducible] T iterar tabla QuinceMenos.pendientes
variable {x w i d : ℕ}

theorem presente {l : List ℕ} (p : i∈l) : (cubreLista l).testBit i=true := by
  induction l with
  | nil => contradiction
  | cons a xs ih =>
    rw [cubreLista,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp p with rfl|p
    · exact Or.inl (by simp [Nat.testBit_shiftLeft])
    exact Or.inr (ih p)

theorem fuera_inicio (h : fuera d x=true) (p : viajero x) : False := by
  have b : tabla.testBit (x%589824)=true := by rw [tabla_ok]; exact presente p
  cases d <;> simp [fuera,b] at h

theorem exclusion (u : fuera d x=true) (p : viajero w) (e : iterar i w=x) (l : i≤d) :
    False := by
  induction d generalizing i x with
  | zero =>
    rw [show i=0 by omega,iterar] at e
    exact fuera_inicio u (e ▸ p)
  | succ d ih =>
    cases i with
    | zero =>
      rw [iterar] at e
      exact fuera_inicio u (e ▸ p)
    | succ i =>
      rw [fuera,Bool.and_eq_true,Bool.and_eq_true] at u
      rw [sumar,iterar,iterar,T] at e
      split at e
      · exact ih u.1.2 (by omega : iterar i w=2*x) (by omega)
      have t := u.2
      rw [show x%3=2 by omega] at t
      exact ih (x:=(2*x-1)/3) t (by omega : iterar i w=(2*x-1)/3) (by omega)

theorem nadie (p : viajero w) (e : iterar i w=Z 0) : 16≤ i :=
  le_of_not_gt fun l=>exclusion controlZ p e (by omega)

theorem ligero (p : CodexBPuestoLigero.ligero w) (e : iterar i w=Z 0) : 45≤ i := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (nadie p.1 e)
  by_contra! l
  exact CodexBVDeLaExcepcion.faltan 0 ⟨w,p,t,by omega,e⟩

end CodexBNadieAntesDe16
#print axioms CodexBNadieAntesDe16.nadie
#print axioms CodexBNadieAntesDe16.ligero
