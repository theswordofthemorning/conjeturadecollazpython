import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Codex B. Un árbol de bits con bloques completos en cada nodo y una
   parte ternaria de masa positiva. Se pueden alternar las lecturas
   adaptativamente. El orden de las consultas puede depender de todo
   el prefijo ya visto. -/
namespace CodexBMemoria

variable {X Y : Type}

inductive Camino {A : Type} {b : ℕ} (paso : A → Fin b → A)
    (vivo objetivo : A → Prop) : A → Prop where
  | aqui {a : A} : vivo a → objetivo a → Camino paso vivo objetivo a
  | luego {a : A} (i : Fin b) : vivo a → Camino paso vivo objetivo (paso a i) →
      Camino paso vivo objetivo a

theorem Camino.base {A : Type} {b : ℕ} {paso : A → Fin b → A}
    {vivo objetivo : A → Prop} {a : A} (h : Camino paso vivo objetivo a) : vivo a := by
  cases h with
  | aqui h _ => exact h
  | luego _ h _ => exact h

def lleno (paso : X → Fin 2 → X) (vivo : X → Prop) : ℕ → X → Prop
  | 0, x => vivo x
  | n+1, x => vivo x ∧ ∀ i, lleno paso vivo n (paso x i)

structure Marco (X Y : Type) where
  bit : X → Fin 2 → X
  trito : Y → Fin 3 → Y
  bueno : X → Prop
  masa : Y → ℝ
  rango : ∀ y, 0 ≤ masa y ∧ masa y ≤ 1
  media : ∀ y, masa (trito y 0)+masa (trito y 1)+masa (trito y 2)=3*masa y
  bloques : ∀ k x, bueno x → Camino bit bueno (lleno bit bueno k) x
  denso : ∀ y, 0 < masa y → ∀ r : ℝ, r<1 →
      Camino trito (fun t=>0<masa t) (fun t=>r<masa t) y
  pideBit : X → Y → Bool
  alcanzado : X → Y → Prop
  leeBit : ∀ x y, alcanzado x y → pideBit x y=true → ∀ i, alcanzado (bit x i) y
  leeTrito : ∀ x y, alcanzado x y → pideBit x y=false → ∀ i, alcanzado x (trito y i)

variable (M : Marco X Y)

/-- Se puede dejar el producto en a lo sumo n consultas. -/
def sale : ℕ → X → Y → Prop
  | 0, x, y => ¬M.bueno x ∨ M.masa y ≤ 0
  | n+1, x, y => ¬M.bueno x ∨ M.masa y ≤ 0 ∨
    (M.pideBit x y=true ∧ ∃ i, sale n (M.bit x i) y) ∨
    (M.pideBit x y=false ∧ ∃ i, sale n x (M.trito y i))

def cerca (k : ℕ) : Prop := ∀ x y, M.alcanzado x y → sale M k x y

theorem tercio {y : Y} {a : ℝ} (h : ∀ i, M.masa (M.trito y i) ≤ a) (i : Fin 3) :
    a-M.masa (M.trito y i) ≤ 3*(a-M.masa y) := by
  have b:=M.media y
  have g : i=0 ∨ i=1 ∨ i=2 := by revert i; decide
  rcases g with h0|h1|h2
  · rw [h0]; linarith [h 1,h 2]
  · rw [h1]; linarith [h 0,h 2]
  · rw [h2]; linarith [h 0,h 1]

theorem agranda {n : ℕ} {a b : ℝ} (g : a ≤ 3*b) :
    (3:ℝ)^n*a ≤ 3^(n+1)*b := by
  rw [pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left g (by positivity)

/-- Llegar a un prefijo de masa nula requiere perder al menos 3^(-n)
    de la masa, cuando cualquier lectura binaria es segura n pasos. -/
theorem perdida {k : ℕ} {x : X} {y : Y}
    (c : lleno M.bit M.bueno k x) (h : sale M k x y) :
    1 ≤ (3:ℝ)^k*(1-M.masa y) := by
  induction k generalizing x y with
  | zero =>
    rw [lleno] at c
    rw [sale] at h
    rw [pow_zero,one_mul]
    linarith [h.resolve_left (not_not.mpr c)]
  | succ n ih =>
    rw [lleno] at c
    rw [sale] at h
    rcases h with e|e|⟨_,i,e⟩|⟨_,i,e⟩
    · exact False.elim (e c.1)
    · exact le_trans (one_le_pow₀ (by norm_num : 1≤(3:ℝ)))
        (le_mul_of_one_le_right (by positivity) (by linarith))
    · exact le_trans (ih (c.2 i) e) (agranda (by linarith [(M.rango y).2]))
    · have g : lleno M.bit M.bueno n x := by
        have mono : ∀ j z, lleno M.bit M.bueno (j+1) z → lleno M.bit M.bueno j z := by
          intro j
          induction j with
          | zero => intro z p; exact p.1
          | succ j hj =>
            intro z p
            rw [lleno] at p ⊢
            exact ⟨p.1,fun q=>hj _ (p.2 q)⟩
        exact mono n x c
      exact le_trans (ih g e) (agranda (tercio M (fun t=>(M.rango (M.trito y t)).2) i))

/-- Para un prefijo binario fijo, el tope de masa en los nodos donde
    se pide bit se propaga a través de cualquier espera ternaria. -/
theorem perdidaRelativa {x : X} {r A : ℝ} (g : M.bueno x) (p : 0≤r)
    (mayor : ∀ y, M.alcanzado x y → M.masa y≤A)
    (pide : ∀ y, M.alcanzado x y → M.pideBit x y=true → M.masa y≤r)
    {n : ℕ} {y : Y} (ay : M.alcanzado x y) (h : sale M n x y) :
    A-r ≤ (3:ℝ)^n*(A-M.masa y) := by
  induction n generalizing y with
  | zero =>
    rw [sale] at h
    rw [pow_zero,one_mul]
    linarith [h.resolve_left (not_not.mpr g)]
  | succ n ih =>
    have eleva : M.masa y≤r → A-r≤(3:ℝ)^(n+1)*(A-M.masa y) := by
      intro c
      have u:=le_mul_of_one_le_left (sub_nonneg.mpr (mayor y ay))
        (one_le_pow₀ (n:=n+1) (by norm_num : 1≤(3:ℝ)))
      linarith
    rw [sale] at h
    rcases h with e|e|⟨t,_⟩|⟨t,i,e⟩
    · exact False.elim (e g)
    · exact eleva (by linarith)
    · exact eleva (pide y ay t)
    have a:=M.leeTrito x y ay t
    exact le_trans (ih (a i) e) (agranda (tercio M (fun u=>mayor _ (a u)) i))

theorem propaga {k : ℕ} (c : cerca M k) {r : ℝ} (p : 0≤r)
    {x : X} (g : M.bueno x)
    (s : ∀ y, M.alcanzado x y → M.pideBit x y=true → M.masa y≤r) :
    ∀ y, M.alcanzado x y → M.masa y≤r := by
  intro y ay
  let S : Set ℝ := {z | ∃ b, M.alcanzado x b ∧ M.masa b=z}
  let A := sSup S
  have ac : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨b,_,rfl⟩
    exact (M.rango b).2
  have mayor : ∀ b, M.alcanzado x b → M.masa b≤A :=
    fun b ab=>le_csSup ac ⟨b,ab,rfl⟩
  have k0 : 0<(3:ℝ)^k := by positivity
  have hi : A≤A-(A-r)/(3:ℝ)^k := by
    apply csSup_le (s:=S) ⟨M.masa y,y,ay,rfl⟩
    rintro _ ⟨b,ab,rfl⟩
    have f:=perdidaRelativa M g p mayor s ab (c _ _ ab)
    apply le_sub_comm.mpr
    apply (div_le_iff₀ k0).mpr
    rw [mul_comm]
    exact f
  apply le_trans (mayor _ ay)
  have u : (A-r)/(3:ℝ)^k≤0 := by linarith
  have m:=(div_le_iff₀ k0).mp u
  linarith

noncomputable def umbral (k : ℕ) : ℝ := 1-1/(3:ℝ)^k

theorem umbral_pos (k : ℕ) : 0≤umbral k := by
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity : 0<(3:ℝ)^k),one_mul]
  exact one_le_pow₀ (by norm_num)

theorem limite {k : ℕ} (c : cerca M k) {x : X} (g : M.bueno x) :
    ∀ y, M.alcanzado x y → M.masa y≤umbral k := by
  induction M.bloques k x g with
  | @aqui a h l =>
    intro y ay
    have q:=perdida M l (c _ _ ay)
    unfold umbral
    apply le_sub_comm.mpr
    rw [div_le_iff₀ (by positivity : 0<(3:ℝ)^k),mul_comm]
    exact q
  | @luego a i h d ih =>
    apply propaga M c (umbral_pos k) h
    intro y ay b
    exact ih d.base y (M.leeBit _ _ ay b i)

theorem pideEnLleno {k : ℕ} {x : X} {y : Y}
    (g : M.alcanzado x y) (t : 0<M.masa y) (b : lleno M.bit M.bueno k x)
    (s : sale M k x y) :
    ∃ a, M.bueno a ∧ M.alcanzado a y ∧ M.pideBit a y=false := by
  induction k generalizing x with
  | zero =>
    rw [sale] at s
    exact False.elim (s.elim (fun e=>e b) (not_le.mpr t))
  | succ n ih =>
    rw [lleno] at b
    rw [sale] at s
    rcases s with h|h|⟨p,i,h⟩|⟨p,_⟩
    · exact False.elim (h b.1)
    · exact False.elim (not_le.mpr t h)
    · exact ih (M.leeBit _ _ g p i) (b.2 i) h
    · exact ⟨x,b.1,g,p⟩

theorem pideTrito {k : ℕ} (c : cerca M k) {x : X} {y : Y}
    (g : M.bueno x) (t : 0<M.masa y) (r : M.alcanzado x y) :
    ∃ a, M.bueno a ∧ M.alcanzado a y ∧ M.pideBit a y=false := by
  induction M.bloques k x g with
  | aqui _ h => exact pideEnLleno M r t h (c _ _ r)
  | @luego a i b d ih =>
    cases p:M.pideBit a y with
    | false => exact ⟨a,b,r,p⟩
    | true => exact ih d.base (M.leeBit _ _ r p i)

/-- No hay distancia uniforme a la salida. La formulación cubre
    políticas deterministas con memoria arbitraria. -/
theorem sinCota {x : X} {y : Y}
    (g : M.bueno x) (t : 0<M.masa y) (r : M.alcanzado x y) (k : ℕ) :
    ¬cerca M k := by
  intro c
  have u : umbral k<1 := sub_lt_self _ (by positivity)
  induction M.denso y t (umbral k) u generalizing x with
  | aqui _ h => exact not_le.mpr h (limite M c g _ r)
  | @luego b i p d ih =>
    obtain ⟨a,ba,ra,m⟩:=pideTrito M c g p r
    exact ih ba d.base (M.leeTrito _ _ ra m i)

theorem bloquesAdaptativos {x : X} {y : Y}
    (g : M.bueno x) (t : 0<M.masa y) (r : M.alcanzado x y) (k : ℕ) :
    ∃ a b, M.alcanzado a b ∧ ¬sale M k a b := by
  by_contra h
  apply sinCota M g t r k
  intro a b v
  by_contra p
  exact h ⟨a,b,v,p⟩

#print axioms propaga
#print axioms limite
#print axioms pideTrito
#print axioms bloquesAdaptativos
end CodexBMemoria
