import CodexBLeyUniformeDatos

/- Codex B · Una frecuencia común sólo en los pasos ternarios ya basta
   para separar los datos que se pueden aproximar por tablas ternarias.
   Se reutiliza la descomposición de la ley uniforme de R61. -/
namespace CodexBMezclaTernaria
open Finset Filter Topology CodexBPeriodicas CodexBDiscrepancia
open CodexBMediaComun CodexBMezclaPeriodica CodexBDatosPeriodicos
open CodexBLeyDeUnaTabla CodexBLeyUniformeDatos
open scoped Classical
variable {α : Type} {f g : ℕ → α} {A B : ℕ → Prop} {m k : ℕ}
variable {μ ε : ℝ} {δ : (α → Prop) → ℝ}

def Ternario (f : ℕ → α) :=
  ∀ ε : ℝ, 0<ε → ∃ k g, Tabla (3^k) g ∧ Ajuste f g ε
def ComunTres (B : ℕ → Prop) (μ : ℝ) :=
  ∀ r k, Tendsto (media (sobre B r (3^k))) atTop (𝓝 μ)
def Fijo (m : ℕ) (B : ℕ → Prop) (μ : ℝ) :=
  ∀ r, Tendsto (media (sobre B r m)) atTop (𝓝 μ)

theorem aproxima (a : Ternario f) : Aproximable f := by
  intro ε h
  obtain ⟨k,g,p,v⟩ := a ε h
  exact ⟨_,g,by positivity,p,v⟩

theorem reparte (p : Periodica A m) (l : 0<m) (g : Fijo m B μ) :
    Tendsto (media (Ambos A B)) atTop (𝓝 (μ*(cuenta A m:ℝ)/m)) := by
  classical
  have w := tendsto_finsetSum (f:=fun i n=>media (sobre B i m) n)
    (a:=fun _=>μ) ((range m).filter A) (fun i _=>g i)
  apply todo l
  have e : (fun n:ℕ=>media (Ambos A B) (m*n))=
      (fun n:ℕ=>(∑ i∈(range m).filter A, media (sobre B i m) n)/(m:ℝ)) := by
    funext n
    unfold media
    rw [cuenta_bloques p,Nat.cast_sum,Nat.cast_mul]
    simp only [div_eq_mul_inv,←sum_mul,mul_inv]
    ac_rfl
  rw [e]
  simpa [cuenta,mul_comm] using w.div_const (m:ℝ)

theorem periodo (l : 0<m) (p : Tabla m g) (c : Fijo m B μ) (e : 0<ε) :
    ∀ᶠ N in atTop, ∀ A, |junta g B A N-μ*freq g A m|<ε := by
  let lee (S : Fin m → Prop) (x : ℕ) := S ⟨x%m,Nat.mod_lt _ l⟩
  have w (S : Fin m → Prop) : Periodica (lee S) m := by
    intro x y u
    have v : (⟨x%m,Nat.mod_lt _ l⟩:Fin m)=⟨y%m,Nat.mod_lt _ l⟩ := Fin.ext u
    unfold lee
    rw [v]
  have v : ∀ᶠ N in atTop, ∀ S : Fin m → Prop,
        |media (Ambos (lee S) B) N - μ * media (lee S) m| < ε := by
    apply eventually_all.mpr
    intro S
    have u := Metric.tendsto_nhds.mp (reparte (w S) l c) ε e
    simpa only [Real.dist_eq,media,←mul_div_assoc] using u
  refine v.mono (fun N h A=>?_)
  let S (i : Fin m) := A (g i.val)
  have z : dato g A=lee S := by
    funext x
    exact congrArg A (p (show x ≡ x%m [MOD m] from (Nat.mod_mod x m).symm))
  rw [junta,freq,z]
  exact h S

theorem compara (l : 0<m) (p : Tabla m g) (c : Fijo m B μ) (e : 0<ε)
    (v : Ajuste f g ε) :
    ∀ᶠ N in atTop, ∀ A, |junta f B A N-μ*freq g A m|<2*ε := by
  refine ((periodo l p c e).and (v.and (eventually_ge_atTop 1))).mono ?_
  rintro N ⟨a,b,h⟩ A
  have w : |junta f B A N-junta g B A N| ≤ ε := by
    apply diferencia h _ b
    intro x t
    have s : f x=g x := of_not_not t
    simp only [Ambos,dato,s]
  rw [two_mul]
  exact (abs_sub_le _ (junta g B A N) _).trans_lt (add_lt_add_of_le_of_lt w (a A))

theorem uniforme (a : Ternario f) (q : Ley f δ) (c : ComunTres B μ) (lo : 0≤μ) (hi : μ≤1) (e : 0<ε) :
    ∀ᶠ N in atTop, ∀ A, |junta f B A N-μ*δ A|<ε := by
  have w : 0<ε/4 := by positivity
  obtain ⟨k,g,p,v⟩ := a (ε/4) w
  let m := (3:ℕ)^k
  have l : 0<m := by unfold m;positivity
  refine (compara l p (fun i=>c i k) w v).mono (fun N h A=>?_)
  have s : |μ*freq g A m-μ*δ A|≤2*(ε/4) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg lo,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans (margen l p w v q A)
  exact (abs_sub_le _ (μ*freq g A m) _).trans_lt (by linarith only [h A,s])

theorem producto (a : Ternario f) (q : Ley f δ) (c : ComunTres B μ) (lo : 0≤μ) (hi : μ≤1) (A : α → Prop) :
    Tendsto (junta f B A) atTop (𝓝 (μ*δ A)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  exact (uniforme a q c lo hi e).mono (fun N t=>by rw [Real.dist_eq];exact t A)

end CodexBMezclaTernaria
#print axioms CodexBMezclaTernaria.aproxima
#print axioms CodexBMezclaTernaria.uniforme
#print axioms CodexBMezclaTernaria.producto
