import CodexBMinimosPorDibujo

/- Codex B · R193. El ciclo en los mínimos de un viaje que
   eludiera el 1 tiene pendiente estrictamente mayor que uno.
   En algún sitio la sustitución por el mínimo es estricta. -/
namespace CodexBCircuitoDeMinimos
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo impares)
open CodexBPalabrasDeCincoLetras (Dibujo tiempo)
open CodexBCincoPorCuatro (cantidad)
open CodexBMinimosPorDibujo
open CodexBPendienteDeLosSitios (enlace expande)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {S : Set ℕ} {f : ℕ → ℕ} {x y b n i j d : ℕ}
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4000

def suma (r f : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => suma r f x n+r (f^[n] x)

def Crece (f : ℕ → ℕ) (x d : ℕ) := 2^suma largo f x d < 3^suma impares f x d

theorem cotas (f : ℕ → ℕ) (x n : ℕ) : n≤suma largo f x n ∧ suma impares f x n≤n := by
  induction n with
  | zero => simp [suma]
  | succ n ih =>
    rw [suma,suma]
    have a := CodexBRetornoDeLetras.plazo (f^[n] x)
    have e : impares (f^[n] x)≤1 := (CodexBCincoLetras.cotas _).2.2.1
    omega

theorem acota (A : ∀ i, Sitio (f^[i] x) ∧ ¬Identicos (f^[i] x) 1 ∧ f (f^[i] x)≤U (f^[i] x))
    (n : ℕ) : 2^(1636*suma largo f x n)*(f^[n] x)^1636 ≤ 2^(2593*suma impares f x n)*x^1636 := by
  induction n with
  | zero => rw [suma,suma];exact le_rfl
  | succ n ih =>
    obtain ⟨q,h,g⟩ := A n
    have e := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g _)).trans (enlace q h)
    rw [suma,suma,Function.iterate_succ_apply',mul_add,mul_add,pow_add,pow_add,mul_assoc]
    exact (Nat.mul_le_mul_left _ e).trans (by
      rw [mul_left_comm, mul_comm (2^(2593*suma impares f x n)),mul_assoc]
      exact Nat.mul_le_mul_left _ ih)

theorem vuelta_crece
    (A : ∀ i, Sitio (f^[i] x) ∧ ¬Identicos (f^[i] x) 1 ∧ f (f^[i] x)≤U (f^[i] x))
    (l : 0<d) (k : d<1636) (h : f^[d] x=x) : Crece f x d := by
  have u := acota A d
  rw [h] at u
  have p : 0<x := CodexBInduccionEnCincoLetras.positivo (A 0).1
  have w := Nat.le_of_mul_le_mul_right u (by positivity)
  obtain ⟨a,r⟩ := cotas f x d
  exact expande (l.trans_le a) ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp w) (r.trans_lt k)

theorem real (g : ∀ i<d, f (f^[i] x)=U (f^[i] x)) : f^[d] x=U^[d] x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',g _ (by omega),
      ih (fun i a=>g i (by omega))]

theorem reemplaza (c : Cerrado S) (p : Menor S b x) (a : ¬Identicos x 1) (l : 0<d)
    (k : d≤1822) (v : (pasa S b)^[d] x=x) :
    ∃ i<d, let y := (pasa S b)^[i] x
           pasa S b y+9*2^tiempo (U y) b ≤ U y := by
  by_contra e
  have r : ∀ i<d, pasa S b ((pasa S b)^[i] x)=U ((pasa S b)^[i] x) := by
    intro i j
    by_contra h
    exact e ⟨i,j,cambia c (mantiene c p i).1 h⟩
  rw [real r] at v
  exact a (CodexBCincoPosiciones.corto (c.sitios p.1) ⟨0,d,l,k,v⟩)

theorem circuito (c : Cerrado S) (u : S.Nonempty) (g : ∀ z∈S, ¬Identicos z 1) (l : b≤4) :
    ∃ x d, Menor S b x ∧ 0<d ∧ d≤cantidad b ∧ (pasa S b)^[d] x=x ∧ Simple b x d (pasa S b) ∧
    Crece (pasa S b) x d ∧
    ∃ i<d, let y := (pasa S b)^[i] x
           pasa S b y+9*2^tiempo (U y) b ≤ U y := by
  obtain ⟨x,d,p,h,r,v,s⟩ := vuelta c u b
  have k : d≤1280 := r.trans ((show cantidad b≤cantidad 4 from
    Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) l)).trans (by decide))
  refine ⟨x,d,p,h,r,v,s,vuelta_crece ?_ h (by omega) v,reemplaza c p (g _ p.1) h (by omega) v⟩
  intro i
  have a := (mantiene c p i).1
  exact ⟨c.sitios a,g _ a,(paso c a b).2.2⟩

end CodexBCircuitoDeMinimos
#print axioms CodexBCircuitoDeMinimos.acota
#print axioms CodexBCircuitoDeMinimos.vuelta_crece
#print axioms CodexBCircuitoDeMinimos.reemplaza
#print axioms CodexBCircuitoDeMinimos.circuito
