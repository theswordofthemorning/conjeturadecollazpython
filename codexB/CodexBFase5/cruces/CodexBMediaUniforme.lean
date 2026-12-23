import CodexBMediaBinomial
import CodexBFraccionCiclo

/- Codex B · Para rectas de paso positivo, incluso una cota media
   en prefijos arbitrariamente largos, cobrándose sólo el plazo
   a quienes no lleguen, exige una cota uniforme en cada fila. -/
namespace CodexBMediaUniforme
open Salidas Reinicios Finset CodexBPendientesImpares CodexBFormaReducida
open CodexBPendientePorCita CodexBMediaBinomial CodexBReduccionClasica
attribute [local irreducible] T iterar peso
variable {x y a b d e H K L n N C A B : ℕ} {f : ℕ → ℕ}

def Cobro (x A y B N L : ℕ) (f : ℕ → ℕ) :=
  ∀ n<N, f n<L → Cita (f n) (x+A*n) (y+B*n)

def Media (x A y B : ℕ) := ∃ C, ∀ L N₀ : ℕ, ∃ N≥N₀, ∃ f,
    Cobro x A y B N L f ∧ ∑ i ∈ range N, f i ≤ C*N

def desde (x y C : ℕ) := 2*(umbral x y (bits (2*C+1))+2^bits (2*C+1))

theorem tramos (h : ∀ M, H≤M → M+K≤N → (2*C+1)*K≤∑ i ∈ range K, f (M+i))
    (r : ℕ) (l : H+K*r≤N) : (2*C+1)*(K*r)≤∑ i ∈ range (H+K*r), f i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,←add_assoc] at l
    rw [Nat.mul_succ,←add_assoc H,mul_add,sum_range_add]
    exact Nat.add_le_add (ih (by omega)) (h _ (by omega) l)

theorem prefijo (p : 0<K) (l : 2*(H+K)≤N)
    (h : ∀ M, H≤M → M+K≤N → (2*C+1)*K≤∑ i ∈ range K, f (M+i)) :
    C*N<∑ i ∈ range N, f i := by
  let r := (N-H)/K
  have g : H+K*r≤N ∧ N<2*(K*r) := by
    have t := Nat.mod_add_div (N-H) K
    have e := Nat.mod_lt (N-H) p
    unfold r;omega
  have v := tramos h r g.1
  apply lt_of_lt_of_le _ (v.trans (sum_le_sum_of_subset_of_nonneg
    (range_mono g.1) (fun _ _ _=>Nat.zero_le _)))
  have u := Nat.mul_le_mul_left C g.2.le
  rw [add_mul,one_mul,mul_assoc 2,mul_left_comm 2 C] -- se conserva el margen positivo
  omega

theorem caro (p : Odd a) (q : Odd b) (v : forma d x a≠forma e y b) (l : desde x y C≤N)
    (t : Cobro x (2^d*a) y (2^e*b) N (bits (2*C+1)) f) :
    C*N<∑ i ∈ range N, f i := by
  unfold desde at l
  apply prefijo (by positivity) l
  intro M u h
  exact bloque p q v (by omega : 0<2*C+1) u (fun _ e=>t _ (e.trans_le h))

theorem criterio (p : Odd a) (q : Odd b) :
    Media x (2^d*a) y (2^e*b) ↔ forma d x a=forma e y b := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨N,l,f,t,g⟩ := h (bits (2*C+1)) (desde x y C)
    by_contra v
    exact (caro p q v l t).not_ge g
  intro v
  obtain ⟨D,h⟩ := (exacta p q).mpr v
  exact ⟨D,fun L N=>⟨N,le_rfl,fun _=>D,fun n _ _=>h n,by simp [mul_comm]⟩⟩

theorem uniforme (p : 0<A) (q : 0<B) :
    Media x A y B ↔ Acotada x A y B := by
  obtain ⟨d,a,r,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  obtain ⟨e,b,s,rfl⟩ := Nat.exists_eq_two_pow_mul_odd q.ne'
  rw [criterio r s,exacta r s]

theorem clasico (p : 0<A) (q : 0<B) :
    Media x A y B ↔ Clasica x A y B := by
  obtain ⟨d,a,r,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  obtain ⟨e,b,s,rfl⟩ := Nat.exists_eq_two_pow_mul_odd q.ne'
  rw [criterio r s,clasica r s]

theorem cuatro (x : ℕ) :
    (∃ d, iterar d x=1) ↔ ∃ s, 0<s ∧ Media x (3*s) x (4*s) := by
  rw [CodexBFraccionCiclo.uno]
  exact exists_congr (fun s=>and_congr_right (fun p=>
    (clasico (by positivity) (by positivity)).symm))

end CodexBMediaUniforme
#print axioms CodexBMediaUniforme.tramos
#print axioms CodexBMediaUniforme.prefijo
#print axioms CodexBMediaUniforme.caro
#print axioms CodexBMediaUniforme.criterio
#print axioms CodexBMediaUniforme.uniforme
#print axioms CodexBMediaUniforme.clasico
#print axioms CodexBMediaUniforme.cuatro

