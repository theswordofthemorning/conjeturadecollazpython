/- Dos conjuntos de preguntas restantes. Los relojes de las hipótesis quedan libres. -/
import CimaRama

namespace PlazoRama
open Salidas Copa SieteRelojes Segunda PruebaM PodaM

def escalaQ (k : Nat) := (k+1).log2/2
def FaltaQ (k : Nat) := ¬Exito (escalaQ k) 1 (Q k)
def FaltaM (n : Nat) := ¬Exito n.log2 7 (destino 0 n)

theorem costeQ (k : Nat) : 5*3^(escalaQ k+1)≤4*Q k+1 := by
  have ht := Nat.log2_self_le (n:=k+1) (by omega)
  have hu : 3^(escalaQ k)≤2^((k+1).log2) := by
    have hp := Nat.pow_le_pow_left (by decide : 3≤2^2) (escalaQ k)
    rw [← Nat.pow_mul] at hp
    exact Nat.le_trans hp (Nat.pow_le_pow_right (by decide) (by unfold escalaQ; omega))
  rw [Nat.pow_succ]
  unfold Q
  omega

theorem plazoQ (k : Nat) :
    FaltaQ k ↔ ¬Cita (escalaQ k+1) (Q k) (destino (Q k) 1) := by
  rw [FaltaQ,fisica (costeQ k)]

theorem plazoM {n : Nat} (hn : 13≤n) : FaltaM n ↔ ¬Encuentro n n.log2 := by
  rw [FaltaM,criterio hn (Nat.log2_self_le (by omega))]

theorem collatz : CotaRama.Ley ↔
    ∀ k, FaltaQ k → Junta (Q k) (destino (Q k) 1) := by
  constructor
  · intro h k _
    exact CotaRama.comun (h _ (by unfold Q; omega)) (h _ (by rw [siguiente]; omega))
  intro h
  apply Segunda.criterio.mpr
  intro k
  refine ⟨1,by decide,by decide,?_⟩
  by_cases he : Exito (escalaQ k) 1 (Q k)
  · exact (cert he).junta
  exact h k he

theorem con_siete : CotaRama.Ley ↔ ∀ k, FaltaQ k → Banda.Acierto (Q k) := by
  rw [Segunda.criterio]
  constructor
  · exact fun h k _ => h k
  intro h k
  by_cases he : Exito (escalaQ k) 1 (Q k)
  · exact ⟨1,by decide,by decide,(cert he).junta⟩
  exact h k he

theorem restantes : Mersenne ↔ ∀ n, 13≤n → FaltaM n →
    Pendiente (A n) → Junta (M (A n)) (729*M (A n)) := by
  constructor
  · exact fun h n _ _ hp => resto.mp h _ hp
  intro h
  apply resto.mpr
  intro a hp
  have hl := hp.1
  have ho := hp.2.1
  let n := (a-13)/2
  have he : A n=a := by unfold A n; omega
  have hn : 13≤n := by unfold n; omega
  rw [←he]
  by_cases hu : Exito n.log2 7 (destino 0 n)
  · exact Cita.junta (basta hn hu)
  exact h n hn hu (by rwa [he])

theorem mersenne : Mersenne ↔ ∀ n, 13≤n → FaltaM n →
    Junta (M (A n)) (729*M (A n)) := by
  constructor
  · intro h n hn _
    exact NucleoPositivo.mersenne.mp h _ (by unfold A; omega) (by unfold A; omega)
  exact fun h => restantes.mpr (fun n hn hf _ => h n hn hf)

#print axioms collatz
#print axioms con_siete
#print axioms mersenne
#print axioms restantes
end PlazoRama
