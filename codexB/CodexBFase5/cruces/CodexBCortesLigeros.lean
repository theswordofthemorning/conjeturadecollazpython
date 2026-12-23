import CodexBPesoDeUnaOrbitaAcotada

/- Codex B · R176. Una fecha es ligera si su denominador
   reducido queda por debajo del umbral fijado para la fecha. La prueba de ligereza sólo usa la palabra de T. -/
namespace CodexBCortesLigeros
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBDenominadorDelDibujo (den margen limite)
open CodexBDosCortesSinRetorno (menor)
open CodexBIndicioEnDosFechas (Indicio Ligera minima vuelve)
open CodexBPesoDeUnaOrbitaAcotada (Acotada acota domina)
open CodexBEntrada (Repite)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x i j h H M : ℕ}
set_option maxHeartbeats 1450000

theorem simultaneas (a : Ligera x i) (b : Ligera x (i+h)) :
    (i+1)^2*(den i x+den (i+h) x)<2^(i+h) := by
  have u := Nat.mul_le_mul_right (den (i+h) x) (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left (by omega : i+1 ≤ i+h+1) 2))
  have v := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right i h)
  unfold Ligera at a b
  rw [mul_add]
  simp only [mul_assoc] at u a b
  omega

def demora (x H : ℕ) := 2^H*(2^H+1)*x

theorem indicio (p : 0<x) (l : h≤H) (t : demora x H ≤ i+1)
    (a : Ligera x i) (b : Ligera x (i+h)) : Indicio x i h := by
  have z := Nat.pow_le_pow_right (by decide : 0<2) l
  have u : 2^h*(2^h+1)*x ≤ i+1 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul z (Nat.add_le_add_right z 1))).trans t
  unfold Indicio
  apply Nat.lt_of_mul_lt_mul_left (a:= i+1)
  calc
    _ = (i+1)^2*(den i x+den (i+h) x)*((2^h+1)*x) := by ring
    _ < 2^(i+h)*((2^h+1)*x) := Nat.mul_lt_mul_of_pos_right (simultaneas a b) (by positivity)
    _ = 2^h*(2^h+1)*x*2^i := by rw [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_right _ u

theorem separacion (p : 0<x) (f : ¬Repite x) (r : 0 < i) (l : 0<h)
    (a : Ligera x i) (b : Ligera x (i+h)) : i+1<demora x h :=
  lt_of_not_ge (fun t=>f (vuelve p r l (indicio p le_rfl t a b)))

theorem grande (p : 0<x) (u : Acotada x M) (l : 12*M*M < i) (e : iterar i x≠x) :
    2^i≤2*den i x*M := by
  have t : Nat.dist x (iterar i x)≤M :=
    (menor _ _).trans (max_le (by simpa only [iterar] using u 0) (u i))
  have b := (limite e).trans (Nat.mul_le_mul_left _ t)
  have g := domina p u l
  rw [margen,Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega : 3^peso i x≤2^i)] at b
  rw [mul_assoc]
  omega

theorem exacta (p : 0<x) (u : Acotada x M) (l : 12*M*M < i) (r : 11 ≤ i) :
    Ligera x i ↔ iterar i x=x := by
  refine ⟨fun t=>Classical.byContradiction (fun e=>?_),minima r⟩
  have f : M≤(i+1)^2 := by
    have g : 0<M := p.trans_le (by simpa only [iterar] using u 0)
    have : M≤12*M*M := Nat.le_mul_of_pos_left _ (by positivity)
    exact le_trans (by omega : M ≤ i+1) (by rw [pow_two];exact Nat.le_mul_of_pos_left _ (by omega))
  apply Nat.not_lt_of_ge _ t
  calc
    _ ≤ _ := grande p u l e
    _ ≤ 2*den i x*(i+1)^2 := Nat.mul_le_mul_left _ f
    _ = _ := by ring

theorem al_final (p : 0<x) (r : Repite x) :
    ∃ N, ∀ i, N < i → (Ligera x i ↔ iterar i x=x) := by
  obtain ⟨m,t⟩ := acota r
  exact ⟨12*m*m+11,fun i l=>exacta p t (by omega) (by omega)⟩

end CodexBCortesLigeros
#print axioms CodexBCortesLigeros.simultaneas
#print axioms CodexBCortesLigeros.indicio
#print axioms CodexBCortesLigeros.separacion
#print axioms CodexBCortesLigeros.grande
#print axioms CodexBCortesLigeros.exacta
#print axioms CodexBCortesLigeros.al_final
