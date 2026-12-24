import CodexBAvocetasElIntervaloDeUnaPalabra

/- Codex B · R782 · Avocetas. Al eliminar el origen de las dos rectas se obtiene un intervalo necesario para C por el determinante. Funciona también si éste se anula. -/
namespace CodexBAvocetasEliminarLaEntrada
variable {D A U B C x R S T M H G : ℤ}

theorem primero (h : D*x=C*A-R) (r : 0≤R) (m : R≤M) : C*A-M≤D*x ∧ D*x≤C*A := by
  omega

theorem sube (a : ℤ) (r : 0≤R) (m : R≤M) : a*R≤max 0 (a*M) := by
  rcases le_total a 0 with t|t
  · exact (mul_nonpos_of_nonpos_of_nonneg t r).trans (le_max_left ..)
  exact (mul_le_mul_of_nonneg_left m t).trans (le_max_right ..)

theorem otro (d : ℤ) (s : 0≤S) (h : S≤H) (t : 0≤T) (g : T≤G) :
    d*(T-S)≤max (d*G) (-d*H) := by
  rcases le_total d 0 with a|a
  · apply le_trans _ (le_max_right ..)
    rw [neg_mul,←mul_neg]
    exact mul_le_mul_of_nonpos_left (by omega) a
  exact (mul_le_mul_of_nonneg_left (by omega) a).trans (le_max_left ..)

theorem intervalo (f : D*x=C*A-R) (e : U*x=C*B+T-S)
    (r : 0≤R) (m : R≤M) (s : 0≤S) (h : S≤H) (t : 0≤T) (g : T≤G) :
    C*(A*U-D*B)≤max 0 (U*M)+max (D*G) (-D*H) ∧
    -C*(A*U-D*B)≤max 0 (-U*M)+max (-D*G) (D*H) := by
  have b : C*(A*U-D*B)=U*R+D*(T-S) := by linear_combination D*e-U*f
  rw [neg_mul C,b,neg_add,←neg_mul U,←neg_mul D]
  exact ⟨add_le_add (sube U r m) (otro D s h t g),
    add_le_add (sube (-U) r m) (by simpa only [neg_neg] using otro (-D) s h t g)⟩

end CodexBAvocetasEliminarLaEntrada
#print axioms CodexBAvocetasEliminarLaEntrada.primero
#print axioms CodexBAvocetasEliminarLaEntrada.sube
#print axioms CodexBAvocetasEliminarLaEntrada.otro
#print axioms CodexBAvocetasEliminarLaEntrada.intervalo
