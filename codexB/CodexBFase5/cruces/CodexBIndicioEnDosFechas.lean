import CodexBDosCortesSinRetorno

/- Codex B · Un solo par que pase esta desigualdad implica
   una repetición dentro del tramo. No se identifica todavía
   la fase exacta de la vuelta. -/
namespace CodexBIndicioEnDosFechas
open Salidas (iterar sumar)
open CodexBDenominadorDelDibujo (den)
open CodexBDosCortesSinRetorno (barrera)
open CodexBEntrada (Repite)
open Finset (range)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x i h j H : ℕ}
set_option maxHeartbeats 1400000

def Indicio (x i h : ℕ) :=
  (2^h+1)*(den i x+den (i+h) x)*((i+1)*x)<2^i
def Par (x i h : ℕ) := (i+1)^2*(den i x+den (i+h) x)<2^i
def Ligera (x i : ℕ) := 2*(i+1)^2*den i x<2^i

theorem repite (p : 0<x) (r : 0 < i) (l : 0<h) (t : Indicio x i h) :
    ∃ a b, a<b ∧ b ≤ i+h ∧ iterar a x = iterar b x := by
  by_contra! f
  have s : Set.InjOn (fun j=>iterar j x) ↑(range i) := by
    intro a la b lb e
    have u := Finset.mem_range.mp la
    have v := Finset.mem_range.mp lb
    rcases lt_trichotomy a b with k|k|k
    · exact (f a b k (by omega) e).elim
    · exact k
    exact (f b a k (by omega) e.symm).elim
  have g : iterar 0 x=x := by rw [iterar]
  exact Nat.not_lt_of_le (barrera p l (by intro e;exact f 0 i r (by omega) (g.trans e.symm)) (by
    intro e;exact f 0 (i+h) (by omega) le_rfl (g.trans e.symm)) s) t

theorem vuelve (p : 0<x) (r : 0 < i) (l : 0<h) (t : Indicio x i h) : Repite x := by
  obtain ⟨a,b,k,_,g⟩ := repite p r l t
  exact Classical.byContradiction (fun e=>k.ne (CodexBEntrada.fuga.mp e g))

theorem par (t : Par x i h) (a : (2^h+1)*x ≤ i+1) : Indicio x i h := by
  apply Nat.lt_of_le_of_lt _ t
  calc
    _ = (2^h+1)*x*((i+1)*(den i x+den (i+h) x)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ a
    _ = _ := by ring

theorem plazo (p : 0<x) (r : (2^H+1)*x < i) (l : 0<h) (u : h≤H) (t : Par x i h) :
    Repite x :=
  vuelve p (by omega) l (par t ((Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) u) 1)).trans (by omega)))

theorem cubo (l : 11 ≤ i) : (i+1)^3≤2^i := by
  induction i,l using Nat.le_induction with
  | base => decide
  | succ i l ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    nlinarith [Nat.zero_le (k^3),Nat.zero_le (k^2)]

theorem barata (l : 11 ≤ i) : 2*(i+1)^2<2^i :=
  lt_of_lt_of_le (by rw [pow_succ' (i+1) 2];exact
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity) : 2*(i+1)^2<(i+1)^3) (cubo l)

theorem minima (r : 11 ≤ i) (e : iterar i x=x) : Ligera x i := by
  rw [Ligera,CodexBDenominadorDelDibujo.uno (by omega) e,mul_one]
  exact barata r

theorem doble (r : 11 ≤ i) (e : iterar i x=x) (v : iterar (i+h) x=x) : Par x i h := by
  rw [Par,CodexBDenominadorDelDibujo.uno (by omega) e,CodexBDenominadorDelDibujo.uno (by omega) v,
      mul_comm]
  exact barata r

end CodexBIndicioEnDosFechas
#print axioms CodexBIndicioEnDosFechas.repite
#print axioms CodexBIndicioEnDosFechas.vuelve
#print axioms CodexBIndicioEnDosFechas.par
#print axioms CodexBIndicioEnDosFechas.plazo
#print axioms CodexBIndicioEnDosFechas.cubo
#print axioms CodexBIndicioEnDosFechas.minima
#print axioms CodexBIndicioEnDosFechas.doble
