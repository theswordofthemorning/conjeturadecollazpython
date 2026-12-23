import CodexBCopiasReloj

/- Codex B · La diferencia de óptimos ya paga algo a plazo finito.
   La primera copia de todos los orígenes dos capas más abajo cabe
   junto a la lista óptima sin V en el mismo corte. -/
namespace CodexBBrechaFinita
open Salidas Finset CodexBReglaV CodexBCancelarV CodexBHojaV CodexBReglasHojas
open CodexBColaV CodexBMedidaV CodexBComparaHojas CodexBCopiasReloj CodexBIgualdadV
variable {s t : Finset ℕ} {n k : ℕ}

noncomputable def rapido (n : ℕ) := maximo (Activas Reloj) peso n
noncomputable def lento (n : ℕ) := maximo (Activas Cancela) peso n

theorem aumento (h : Apta (Activas Cancela) (n+2) s) :
    valor peso s+valor peso (CodexBReglaV.corta n s)/64≤rapido (n+2) := by
  let t := CodexBReglaV.corta n s
  let f : ℕ × ℕ → ℝ := fun p=>peso p.1*(1/64:ℝ)^p.2
  have a : (s ×ˢ ({0} : Finset ℕ)) ∪ (t ×ˢ ({1} : Finset ℕ)) ⊆copias (n+2) s := by
    rintro ⟨x,j⟩ u
    apply pide.mpr
    rcases mem_union.mp u with r|r
    · obtain ⟨q,l⟩ := mem_product.mp r
      have : j=0 := mem_singleton.mp l
      subst j
      exact ⟨q,by simp,(h.1 x q).2⟩
    obtain ⟨q,l⟩ := mem_product.mp r
    have : j=1 := mem_singleton.mp l
    subst j
    have e : x<32^n := (mem_filter.mp q).2
    refine ⟨(mem_filter.mp q).1,by simp;omega,?_⟩
    change 64*x+21<32^(n+2)
    rw [pow_add]
    norm_num
    omega
  have b : Disjoint (s ×ˢ ({0} : Finset ℕ)) (t ×ˢ ({1} : Finset ℕ)) := by
    apply disjoint_left.mpr
    simp
  have u := le_trans (sum_le_sum_of_subset_of_nonneg a (fun p _ _=>by
    change 0≤f p
    have := precio p.1
    unfold f
    positivity)) (inferior h.2)
  rw [sum_union b,sum_product,sum_product] at u
  simpa only [f,sum_singleton,pow_zero,mul_one,pow_one,div_eq_mul_inv,one_mul,←sum_mul,valor,t,rapido] using u

theorem primera (n : ℕ) :
    lento (n+2)+resto (n+2)≤64*diferencia (n+2)+resto n := by
  obtain ⟨s,h,e⟩ := testigo (regla fuerte) peso (n+2)
  have t := aumento h
  have g := varias (regla fuerte) carga h (show n≤n+2 by omega)
  unfold lento diferencia
  rw [e]
  unfold rapido at t
  unfold valor at *
  linarith only [t,g]

theorem cota (n : ℕ) :
    CodexBReglasHojas.corta≤65*diferencia (n+2)+resto n := by
  have p := acota (regla debil) carga (n+2)
  have q := primera n
  unfold CodexBReglasHojas.corta
  unfold techo at p
  unfold lento at q
  unfold diferencia at *
  linarith only [p,q]

end CodexBBrechaFinita

#print axioms CodexBBrechaFinita.aumento
#print axioms CodexBBrechaFinita.primera
#print axioms CodexBBrechaFinita.cota

