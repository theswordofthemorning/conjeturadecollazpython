import CodexBMayorParte

/- Codex B · La suma diádica de ProporcionL aplicada a la condición
   más fuerte, copiar el árbol entero y sus vueltas en una progresión. -/
namespace CodexBConteoUniforme
open Finset CodexBCertificadoLocal CodexBFila CodexBProgresionCopia CodexBMayorParte
variable {D k N x : ℕ} {S : Finset ℕ}

def Estable (k x : ℕ) := Modelo (52*(52*k)) (78*(52*k)) x
def M (k : ℕ) := Modulo (52*(52*k)) (78*(52*k))

theorem tamano (l : 0<k) : 0<M k ∧ M k*2^k≤2^(16225*k) := by
  refine ⟨by unfold M Modulo;positivity,?_⟩
  have a := Nat.pow_le_pow_left (by decide : (3:ℕ)≤2^2) (78*(52*k))
  unfold M Modulo
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)).trans
  rw [←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem seis (l : 0<k) : 6∣M k := by
  have u : 2∣2^(52*(52*k)+1) := dvd_pow_self 2 (by omega)
  have v : 3∣3^(78*(52*k)) := dvd_pow_self 3 (by omega)
  exact Nat.mul_dvd_mul u v

theorem escala (l : 0<k) (h : 16224*k≤D)
    (w : ∀ x∈S, Escala D x ∧ Admite x ∧ ¬Estable k x) :
    S.card*2^k≤14884*2^D := by
  have v : S⊆CodexBVecindad.fuera D (52*k) := by
    intro x g
    obtain ⟨e,p,r⟩ := w x g
    exact of_not_not (fun f=>r (tipico p e (by omega) (by omega) f))
  have u := (Nat.mul_le_mul_right (2^(k+k)) (card_le_card v)).trans
    (CodexBVecindad.cuenta (J:=52*k) (k:=k+k) (by omega) (by omega : 78*(52*k)≤D))
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^k by positivity)
  rw [pow_add,←mul_assoc] at u
  have z := Nat.lt_pow_self (n:=k) (a:=2) (by decide)
  exact u.trans (by rw [mul_right_comm (14884:ℕ)];exact Nat.mul_le_mul_right _ (by omega))

theorem acumulado (l : 0<k) (D : ℕ)
    (w : ∀ x∈S, x<2^D ∧ Admite x ∧ ¬Estable k x) :
    S.card*2^k≤2^(16225*k)+14884*2^D := by
  induction D generalizing S with
  | zero =>
    have e : S ⊆ range 1 := by
      intro x t
      exact mem_range.mpr (by have := (w x t).1;simpa using this)
    have u := card_le_card e
    rw [card_range] at u
    have a : 2^k≤2^(16225*k) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul u a).trans (by rw [one_mul];omega)
  | succ D ih =>
    by_cases h : 16224*k≤D
    · let P := S.filter (fun x=>x<2^D)
      let Q := S.filter (fun x=>2^D≤x)
      have p := ih (S:=P) (fun x t=>⟨(mem_filter.mp t).2,(w x (mem_filter.mp t).1).2⟩)
      have q := escala l h (S:=Q) (by
        intro x t
        obtain ⟨f,g⟩ := mem_filter.mp t
        obtain ⟨e,a⟩ := w x f
        exact ⟨⟨g,by rwa [add_comm]⟩,a⟩)
      have a : S ⊆ P ∪ Q := by
        intro x t
        rcases lt_or_ge x (2^D) with u|u
        · exact mem_union.mpr (.inl (mem_filter.mpr ⟨t,u⟩))
        exact mem_union.mpr (.inr (mem_filter.mpr ⟨t,u⟩))
      have z := Nat.mul_le_mul_right (2^k) ((card_le_card a).trans (card_union_le _ _))
      rw [add_mul] at z
      rw [pow_succ]
      omega
    have t : S ⊆ range (2^(D+1)) := fun x g=>mem_range.mpr (w x g).1
    have u := Nat.mul_le_mul_right (2^k) (card_le_card t)
    rw [card_range,←pow_add] at u
    exact u.trans ((Nat.pow_le_pow_right (by decide) (by omega : D+1+k≤16225*k)).trans
      (by omega))

theorem global (l : 0<k) (h : 2^(16225*k)≤N)
    (w : ∀ x∈S, x<N ∧ Admite x ∧ ¬Estable k x) :
    S.card*2^k≤29770*N := by
  have a : ∃ d, N≤2^d := ⟨N,(Nat.lt_pow_self (by decide)).le⟩
  let d := Nat.find a
  have u : N≤2^d := Nat.find_spec a
  have r : 2^d≤2*N := by
    by_cases z : d=0
    · have : 0<2^(16225*k) := by positivity
      rw [z,pow_zero];omega
    have q : ¬N≤2^(d-1) := Nat.find_min a (show d-1<d by omega)
    have v : 2^d=2*2^(d-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
    omega
  have c := acumulado l d (S:=S)
    (fun x t=>⟨(w x t).1.trans_le u,(w x t).2⟩)
  omega

end CodexBConteoUniforme
#print axioms CodexBConteoUniforme.tamano
#print axioms CodexBConteoUniforme.escala
#print axioms CodexBConteoUniforme.acumulado
#print axioms CodexBConteoUniforme.global
