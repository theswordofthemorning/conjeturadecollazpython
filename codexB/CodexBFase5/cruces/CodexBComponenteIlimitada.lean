import CodexBMenosQueLaRaiz

/- Codex B · Una componente infinita de la red necesitaría
   escapar sin repetir en Collatz. La implicación es unilateral. -/
namespace CodexBComponenteIlimitada
open CodexBUmbralDeUnaRuta CodexBRedDeOmar CodexBRutaAbierta
open CodexBSufijoDeCinco CodexBCuentaAmbosSentidos
open CodexBFilasDeLectura (cadena tramo total)
open CodexBTextoDeUves (lee largo enlace)
open IgualdadIdentitaria (camino camino_suma)
open scoped Classical
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes camino
variable {x y z a b i j n m : ℕ}

def grupo (x : ℕ) := {y : ℕ | Misma x y}
def terminal (x : ℕ) := ∀ y n, Ruta x y n → n=0

theorem positiva (p : Ruta x y n) (l : 0<n) : parte n x := by
  rcases primera p with g|⟨d,z,_,_,h,_⟩
  · omega
  cases d <;> rw [enlace] at h <;> exact ⟨_,y,_,h.1,rfl,p⟩

theorem barrera (p : Ruta x z n) (e : terminal z) (h : Misma x y) :
    ∃ m, Ruta y z m := by
  obtain ⟨w,i,j,u,v⟩ := h
  rcases le_total i n with l|l
  · exact ⟨_,une v (anterior u p l)⟩
  have q := anterior p u l
  rw [e _ _ q] at q
  have := sin_tiempo q
  exact ⟨j,this.symm ▸ v⟩

theorem final (h : ¬ilimitada x) : ∃ z n, Ruta x z n ∧ terminal z := by
  unfold ilimitada larga at h
  push Not at h
  obtain ⟨k,g⟩ := h
  have t {u w : ℕ} (p : Ruta x w u) : u≤k := by
    by_contra! l
    exact g u l.le (positiva p (by omega))
  let P (n : ℕ) := ∃ w, Ruta x w n
  let N := Nat.findGreatest P k
  have l : P N := Nat.findGreatest_spec (Nat.zero_le k) (show P 0 from ⟨x,quieta x⟩)
  obtain ⟨z,v⟩ := l
  refine ⟨z,N,v,fun w j u=>?_⟩
  by_contra b
  have f := une v u
  exact Nat.findGreatest_is_greatest (P:=P) (show N<N+j by omega) (t f) ⟨w,f⟩

theorem de_tiempo (p : Ruta x y n) : 2*x+n≤2*y := by
  obtain ⟨L,ll,rfl,e⟩ := p
  clear ll
  induction L generalizing x with
  | nil => rw [lee] at e;rw [largo,e,add_zero]
  | cons d L ih =>
    rw [lee] at e
    obtain ⟨w,u,v⟩ := e
    have := orden u
    have := ancho d
    have := ih v
    rw [largo];omega

theorem exacta : (grupo x).Infinite ↔ ilimitada x := by
  constructor
  · intro h
    by_contra g
    obtain ⟨z,n,p,v⟩ := final g
    obtain ⟨y,q,l⟩ := h.exists_gt z
    obtain ⟨_,e⟩ := barrera p v q
    exact l.not_ge (sube e).1
  intro h g
  obtain ⟨b,q⟩ := g.bddAbove
  obtain ⟨m,l,i,y,r,_,_,e⟩ := h (2*b+1)
  have a : y≤b := q (show y∈grupo x from ⟨y,m,0,e,quieta y⟩)
  have := de_tiempo e
  omega

theorem sin_repetir (p : ilimitada x) (l : i<j) : camino i x≠camino j x := by
  obtain ⟨m,u,_,y,_,_,_,L,_,rfl,e⟩ := p (j+1)
  have a : L≠[] := by rintro rfl;rw [largo] at u;omega
  have h := (CodexBUnionCorta.encuentro (cadena a e) e).2.2.2.2.2
  exact h i j l (by simp only [tramo];omega)

theorem escapa (p : ilimitada x) : Function.Injective (fun i=>camino i x) := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (sin_repetir p h e).elim
  · exact h
  exact (sin_repetir p h e.symm).elim

theorem no_uno (p : ilimitada x) (i : ℕ) : camino i x≠1 := by
  intro e
  apply sin_repetir p (show i < i+3 by omega)
  rw [camino_suma,e]
  exact (by decide +kernel : 1=camino 3 1)

end CodexBComponenteIlimitada
#print axioms CodexBComponenteIlimitada.barrera
#print axioms CodexBComponenteIlimitada.final
#print axioms CodexBComponenteIlimitada.exacta
#print axioms CodexBComponenteIlimitada.escapa
#print axioms CodexBComponenteIlimitada.no_uno
