import CodexBDatosEnFilas

/- Codex B · Una tabla finita sólo da un número finito de eventos,
   aunque se permita elegir la pregunta después de conocer el corte.
   En el coste del error tampoco interviene la pregunta. -/
namespace CodexBLeyDeUnaTabla
open Finset Filter Topology
open CodexBDatosPeriodicos CodexBPeriodicas CodexBDiscrepancia
open CodexBMediaComun CodexBMezclaPeriodica
open scoped Classical
variable {α : Type} {f g : ℕ → α} {P Q B : ℕ → Prop}
variable {m n N : ℕ} {μ ε : ℝ}

def dato (f : ℕ → α) (A : α → Prop) (x : ℕ) := A (f x)
noncomputable def freq (f : ℕ → α) (A : α → Prop) := media (dato f A)
noncomputable def junta (f : ℕ → α) (B : ℕ → Prop) (A : α → Prop) :=
  media (Ambos (dato f A) B)

theorem comunes : Comun (fun _=>True) 1 := by
  intro r u _
  apply tendsto_const_nhds.congr'
  refine (eventually_ge_atTop 1).mono (fun n l=>?_)
  have z : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  rw [media,cuenta,filter_true_of_mem (fun x _=>(show sobre (fun _=>True) r u x from trivial)),card_range,div_self z]

theorem total (f : ℕ → α) (A : α → Prop) :
    junta f (fun _=>True) A=freq f A := by
  have h : Ambos (dato f A) (fun _=>True)=dato f A := by funext x;simp [Ambos]
  rw [junta,h,freq]

theorem ley (l : 0<m) (p : Tabla m g) (c : Comun B μ) (e : 0<ε) :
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
    have u := Metric.tendsto_nhds.mp (mezcla (w S) l c) ε e
    simpa only [Real.dist_eq,media,←mul_div_assoc] using u
  refine v.mono (fun N h A=>?_)
  let S (i : Fin m) := A (g i.val)
  have z : dato g A=lee S := by
    funext x
    exact congrArg A (p (show x ≡ x%m [MOD m] from (Nat.mod_mod x m).symm))
  rw [junta,freq,z]
  exact h S

theorem diferencia (h : 0<N) (p : ∀ x, ¬dif f g x → (P x ↔ Q x))
    (l : (cuenta (dif f g) N:ℝ)≤ε*N) : |media P N-media Q N|≤ε := by
  have v := aproxima (P:=P) (Q:=Q) (R:=dif f g)
    (fun x t=>or_iff_not_imp_right.mpr (fun q=>(p x q).mp t)) N
  have w := aproxima (P:=Q) (Q:=P) (R:=dif f g)
    (fun x t=>or_iff_not_imp_right.mpr (fun q=>(p x q).mpr t)) N
  have a : (cuenta P N:ℝ)≤cuenta Q N+cuenta (dif f g) N := by exact_mod_cast v
  have b : (cuenta Q N:ℝ)≤cuenta P N+cuenta (dif f g) N := by exact_mod_cast w
  rw [media,media,←sub_div,abs_div,abs_of_pos (show 0<(N:ℝ) by positivity)]
  rw [div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [a,b,l]

theorem pronostico (l : 0<m) (p : Tabla m g) (c : Comun B μ) (e : 0<ε)
    (v : Ajuste f g ε) :
    ∀ᶠ N in atTop, ∀ A, |junta f B A N-μ*freq g A m|<2*ε := by
  refine ((ley l p c e).and (v.and (eventually_ge_atTop 1))).mono ?_
  rintro N ⟨a,b,h⟩ A
  have w : |junta f B A N-junta g B A N| ≤ ε := by
    apply diferencia h _ b
    intro x t
    have s : f x=g x := of_not_not t
    simp only [Ambos,dato,s]
  rw [two_mul]
  exact (abs_sub_le _ (junta g B A N) _).trans_lt (add_lt_add_of_le_of_lt w (a A))

end CodexBLeyDeUnaTabla

#print axioms CodexBLeyDeUnaTabla.comunes
#print axioms CodexBLeyDeUnaTabla.ley
#print axioms CodexBLeyDeUnaTabla.diferencia
#print axioms CodexBLeyDeUnaTabla.pronostico
