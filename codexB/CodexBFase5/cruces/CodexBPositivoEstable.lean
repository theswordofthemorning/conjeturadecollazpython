import CodexBSaltoPlazo

/- Codex B · Una prueba que no cambia al aplicar T por encima de M
   tiene densidad positiva si y sólo si se cumple en algún entero
   mayor que M que no sea múltiplo de tres. -/
namespace CodexBPositivoEstable
open Salidas Reinicios Filter Topology Finset CodexBMediaComun
open CodexBDiscrepancia CodexBPeriodicas CollatzLocal.Ceiling
open scoped Classical
variable {P Q : ℕ → Prop} {M b x : ℕ} {p : ℝ}

def Estable (M : ℕ) (P : ℕ → Prop) := ∀ x, M<x → (P (T x) ↔ P x)
def Testigo (M : ℕ) (P : ℕ → Prop) := ∃ b, M<b ∧ ¬3∣b ∧ P b

theorem traduce (h : CommonDensity P p) : Comun P p := by
  intro r u l
  apply (h u r l).congr'
  exact Eventually.of_forall fun n=>by
    simp only [media,cuenta,add_comm (u*_ : ℕ) r]
    rfl

theorem densidad (h : Estable M P) : ∃ p : ℝ, Comun P p := by
  obtain ⟨q,_,g⟩ := CollatzLocal.Narrow.cutoff_density (M:=M+1) (F:=P) h
  exact ⟨q,traduce g⟩

theorem entrada (g : AtSite b b x) :
    ∃ d, iterar d x=b ∧ ∀ i<d, b < iterar i x := by
  obtain ⟨t,e,a⟩ := g
  have u : (collatz^[t] x:ℝ)<((b+1:ℕ):ℝ) := by exact_mod_cast (show collatz^[t] x<b+1 by omega)
  have q (i : ℕ) (l : i<t) : ((b+1:ℕ):ℝ)≤(collatz^[i] x:ℝ) := by exact_mod_cast a i l
  obtain ⟨d,w,l,_⟩ := CodexBCruceDescenso.baja t u q
  refine ⟨d,l.trans e,fun i y=>?_⟩
  have z : i+peso i x<t := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le y.le
    rw [Cota.sumaPeso] at w
    omega
  have hh := a _ z
  rwa [CodexBCruceDescenso.mapa] at hh

theorem conserva (h : Estable M P) (l : M<b) (g : AtSite b b x) : P b ↔ P x := by
  obtain ⟨d,e,a⟩ := entrada g
  have u (i : ℕ) (v : i≤d) : P (iterar i x) ↔ P x := by
    induction i with
    | zero => exact Iff.rfl
    | succ i ih =>
      rw [CodexBVisita.paso,h _ (l.trans (a i v))]
      exact ih (by omega)
  rw [←e]
  exact u _ le_rfl

theorem positiva (g : Estable M P) (h : Comun P p) (r : Testigo M P) : 0<p := by
  obtain ⟨n,l,t,b⟩ := r
  obtain ⟨q,a,v,_⟩ := first_entry_density (b:=n) (B:=n) le_rfl
  have u : ∀ x, AtSite n n x → P x := fun _ c=>(conserva g l c).mp b
  have c : q≤p := le_of_tendsto_of_tendsto (traduce a 0 1 (by decide)) (h 0 1 (by decide))
    (Eventually.of_forall (CodexBDensidadCero.domina u _ _))
  exact ((v.mpr ⟨by omega,t⟩).trans_le c)

theorem nula (h : Comun P p) (g : ¬Testigo M P) : p=0 := by
  have c := h (3*M+1) 3 (by decide)
  have q (i : ℕ) : ¬sobre P (3*M+1) 3 i :=
    fun t=>g ⟨3*M+1+3*i,by omega,by omega,t⟩
  have a (n : ℕ) : media (sobre P (3*M+1) 3) n=0 := by simp [media,cuenta,q]
  exact tendsto_nhds_unique c (tendsto_const_nhds.congr' (Eventually.of_forall fun i=>(a i).symm))

theorem soporte (g : Estable M P) (h : Comun P p) : 0<p ↔ Testigo M P :=
  ⟨fun v=>by_contra (fun l=>v.ne' (nula h l)),positiva g h⟩

theorem cero (g : Estable M P) : Comun P 0 ↔ ¬Testigo M P := by
  refine ⟨fun h t=>(lt_irrefl _) (positiva g h t),fun t=>?_⟩
  obtain ⟨p,h⟩ := densidad g
  rwa [←nula h t]

end CodexBPositivoEstable
#print axioms CodexBPositivoEstable.densidad
#print axioms CodexBPositivoEstable.entrada
#print axioms CodexBPositivoEstable.conserva
#print axioms CodexBPositivoEstable.soporte
#print axioms CodexBPositivoEstable.cero
