import CodexBTramoLocal

/- Codex B · Una sola copia por precisión basta. Se pueden elegir
   los incrementos arbitrariamente y censurar el reloj de L en n.
   Todos los términos del test tienen cálculo finito. -/
namespace CodexBDiagonal
open Filter Salidas Reinicios CodexBEntorno CodexBCima CodexBRecorrido CodexBFila
open CodexBEntrada CodexBLimiteL CodexBPredecesores CodexBPeriodoPrecio
open CodexBDicotomia CodexBLeyVuelta CodexBPeriodoLocal
variable {x n j : ℕ} {d : ℕ → ℕ} {P : ℕ → Prop}


def prueba (x n : ℕ) := insert (n+1) (((Finset.range n).filter
  (fun i=>L^[i+1] x=x)).image (fun i=>i+1))
def reloj (x n : ℕ) := (prueba x n).min' ⟨n+1,Finset.mem_insert_self _ _⟩
def Copias (d : ℕ → ℕ) := ∀ n, 0<d n ∧ 6^n∣d n

theorem lectura (v : Copias d) (h : ∀ᶠ t in cerca, P t) :
    ∃ k, ∀ n≥k, P (d n) := by
  obtain ⟨k,g⟩ := entorno.mp h
  exact ⟨k,fun n u=>g _ (v n).1 (dvd_trans (pow_dvd_pow 6 u) (v n).2)⟩

theorem mem : j∈prueba x n ↔ j=n+1 ∨ (0<j ∧ j≤n ∧ L^[j] x=x) := by
  simp only [prueba,Finset.mem_insert,Finset.mem_image,Finset.mem_filter,Finset.mem_range]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨i,⟨m,q⟩,rfl⟩
    exact ⟨by omega,by omega,q⟩
  rintro ⟨u,l,h⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  exact ⟨i,⟨by omega,h⟩,rfl⟩

theorem cuenta (p : Periodo x j) (l : j≤n) : reloj x n=j := by
  have m : reloj x n ∈ prueba x n := Finset.min'_mem _ _
  have u : reloj x n≤j := Finset.min'_le _ _ (mem.mpr (.inr ⟨p.1,l,p.2.1⟩))
  apply le_antisymm u
  by_contra! v
  rcases mem.mp m with g|⟨q,_,f⟩
  · omega
  exact p.2.2 _ q v f

theorem acotado (p : Admite x) (r : Regresa x) (v : Copias d) :
    ∃ j k, Exacto x j ∧ ∀ n≥k, Periodo (x+d n) j ∧ reloj (x+d n) n=j := by
  obtain ⟨j,h⟩ := CodexBPeriodoPrecio.existe r
  obtain ⟨k,g⟩ := lectura v (transfiere p h)
  exact ⟨j,k+j,h,fun n l=>⟨g n (by omega),cuenta (g n (by omega)) (by omega)⟩⟩

theorem supera (v : Copias d) (s : Diverge x) (N : ℕ) :
    ∃ k, ∀ n≥k, N<reloj (x+d n) n := by
  obtain ⟨k,g⟩ := lectura v (s N)
  refine ⟨k+N,?_⟩
  intro n l
  have m : reloj (x+d n) n ∈ prueba (x+d n) n := Finset.min'_mem _ _
  rcases mem.mp m with f|⟨p,_,q⟩
  · omega
  exact lt_of_not_ge (fun h=>g n (by omega) _ p h q)

theorem detecta (p : Admite x) (v : Copias d) :
    Diverge x ↔ ∀ N, ∃ k, ∀ n≥k, N<reloj (x+d n) n := by
  refine ⟨supera v,fun h=>?_⟩
  apply (largo p).mpr
  intro r
  obtain ⟨j,k,_,f⟩ := acotado p r v
  obtain ⟨a,b⟩ := h j
  exact (b (a+k) (by omega)).ne' (f (a+k) (by omega)).2

theorem criterio :
    (∃ x, 0<x ∧ ¬Repite x) ↔
    ∃ x, Admite x ∧ ∀ N, ∃ k, ∀ n≥k, N<reloj (x+6^n) n := by
  have u : Copias (fun n=>6^n) := fun _=>⟨by positivity,dvd_refl _⟩
  rw [CodexBDicotomia.fuga]
  exact exists_congr (fun x=>and_congr_right (fun h=>detecta h u))

end CodexBDiagonal

#print axioms CodexBDiagonal.cuenta
#print axioms CodexBDiagonal.acotado
#print axioms CodexBDiagonal.supera
#print axioms CodexBDiagonal.detecta
#print axioms CodexBDiagonal.criterio
