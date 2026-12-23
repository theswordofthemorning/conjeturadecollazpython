import CodexBCircuitosSinLimiteDeLetras

/- Codex B · R229. Para cerrar con pendiente expansiva dentro
   de la parte recurrente, al menos un vértice tiene que reunir
   dos alturas diferentes. La obstrucción se mide en bits. -/
namespace CodexBSiElCircuitoSeRealiza
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo impares)
open CodexBPalabrasDeCincoLetras (Dibujo tiempo mantiene observa extiende cotas)
open CodexBCircuitoDeMinimos (suma Crece)
open CodexBCircuitoQueInsiste (Circuito Frecuente)
open CodexBCircuitosSinLimiteDeLetras (Escapa todos)
open CodexBErrorDeOchoUnidades (ocho)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x w N b d m : ℕ} {f r : ℕ → ℕ}
set_option maxHeartbeats 1850000

theorem multiplica (a : ∀ i, let y := f^[i] x; 3^impares y*r y≤2^largo y*r (f y)) (n : ℕ) :
    3^suma impares f x n*r x≤2^suma largo f x n*r (f^[n] x) := by
  induction n with
  | zero => simp [suma]
  | succ n ih =>
    rw [suma,suma,pow_add,pow_add,Function.iterate_succ_apply']
    let y := f^[n] x
    calc
      _ = 3^impares y*(3^suma impares f x n*r x) := by ring
      _ ≤ 3^impares y*(2^suma largo f x n*r y) := Nat.mul_le_mul_left _ ih
      _ = 2^suma largo f x n*(3^impares y*r y) := mul_left_comm ..
      _ ≤ 2^suma largo f x n*(2^largo y*r (f y)) := Nat.mul_le_mul_left _ (a n)
      _ = _ := (mul_assoc ..).symm

theorem dos_alturas (p : Sitio w) (h : Circuito w b) (N : ℕ) :
    ∃ i j, N ≤ i ∧ N≤j ∧ Dibujo (U^[i] w) (U^[j] w) b ∧ U^[i] w≠U^[j] w := by
  classical
  by_contra! t
  obtain ⟨f,x,d,_,_,e,_,g,a⟩ := h
  have u (y : ℕ) : ∃ i, Frecuente w y (b+1) → N ≤ i ∧ Dibujo y (U^[i] w) (b+1) := by
    by_cases q : Frecuente w y (b+1)
    · obtain ⟨i,k,v⟩ := q N
      exact ⟨i,fun _=>⟨k,v⟩⟩
    exact ⟨N,fun c=>False.elim (q c)⟩
  choose j l using u
  let r (y : ℕ) := U^[j y] w
  have z (i : ℕ) : let y := f^[i] x; 3^impares y*r y≤2^largo y*r (f y) := by
    let y := f^[i] x
    obtain ⟨s,v,q⟩ := a i
    obtain ⟨k,A⟩ := l y q
    have v₁ : Frecuente w (f y) (b+1) := by
      have c := (a (i+1)).2.2
      rwa [Function.iterate_succ_apply'] at c
    obtain ⟨o,B⟩ := l (f y) v₁
    have z₁ : U (r y)=r (f y) := by
      rw [show U (r y)=U^[j y+1] w from (Function.iterate_succ_apply' ..).symm]
      apply t _ _ (by omega) o
      rw [Function.iterate_succ_apply']
      intro n c
      exact ((extiende.mp A).2 n c).symm.trans ((v n c).trans (B n (by omega)))
    have z₂ := ocho (mantiene p (j y))
    have z₃ := observa s (mantiene p (j y)) A
    change 3^impares y*r y≤2^largo y*r (f y)
    rw [←z₁,impares,largo,z₃]
    exact z₂.1
  have m := multiplica z d
  rw [e] at m
  exact g.not_ge (Nat.le_of_mul_le_mul_right m (CodexBInduccionEnCincoLetras.positivo (mantiene p (j x))))

theorem hueco (p : Sitio w) (h : Circuito w b) (N : ℕ) :
    ∃ i j, N ≤ i ∧ N≤j ∧ Dibujo (U^[i] w) (U^[j] w) b ∧
      9*2^tiempo (U^[i] w) b ≤ Nat.dist (U^[i] w) (U^[j] w) := by
  obtain ⟨i,j,k,l,e,t⟩ := dos_alturas p h N
  exact ⟨i,j,k,l,e,CodexBMismoViajeEnCincoLetras.separa (mantiene p i) (mantiene p j) e t⟩

theorem supera (p : Sitio w) (h : Circuito w b) (N : ℕ) :
    ∃ i, N ≤ i ∧ 9*2^b<U^[i] w := by
  obtain ⟨i,j,k,l,_,t⟩ := hueco p h N
  have u := (Nat.mul_le_mul_left 9
    (Nat.pow_le_pow_right (by decide : 0<2) (cotas (U^[i] w) b).1)).trans t
  have a := CodexBInduccionEnCincoLetras.positivo (mantiene p i)
  have c := CodexBInduccionEnCincoLetras.positivo (mantiene p j)
  unfold Nat.dist at u
  rcases le_total (U^[i] w) (U^[j] w) with f₀|f₀
  · exact ⟨j,l,by omega⟩
  exact ⟨i,k,by omega⟩

end CodexBSiElCircuitoSeRealiza
#print axioms CodexBSiElCircuitoSeRealiza.multiplica
#print axioms CodexBSiElCircuitoSeRealiza.dos_alturas
#print axioms CodexBSiElCircuitoSeRealiza.hueco
#print axioms CodexBSiElCircuitoSeRealiza.supera

