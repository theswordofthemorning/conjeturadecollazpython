import CodexBAvocetasLasColumnasDeUnSoloResto

/- Codex B · R984 · Avocetas. Cada pareja de índices j e i genera una columna distinta. La suma de las longitudes de los grupos es 3 elevado a t más uno, menos una unidad. -/
namespace CodexBAvocetasCuantasColumnasTieneUnResto
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasElCambioQueSeElige (par interior activa)
open CodexBAvocetasLaVueltaExactaDeLaDistinta (vuelta inversa)
open CodexBAvocetasElRestoQueSobrevive (En Viva)
open CodexBAvocetasTodoRestoEnCadaAlturaGrande (simultaneas)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasElAmarreHastaVeinteVecesD (criterio)
open CodexBAvocetasUnaCadenaEnCadaAltura (excluye)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasCertificado (lectura)
open IgualdadIdentitaria (Collatz)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s t q : ℕ}
open CodexBAvocetasLasColumnasDeUnSoloResto (residuo columna resto unico unidad cabe)
theorem total (t : ℕ) :
    (∑ j∈range (t+1), 2*3^j)+1=3^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ,pow_succ 3 (t+1)];omega

theorem orden (v : b%3≠0) (p : 3^s*b=3^t*c) : s≥t := by
  by_contra! l
  have d : 3^s*3∣3^s*b := by
    rw [p,←pow_succ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ l) _
  exact v (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (by positivity) d))

theorem unicas (v : 0<l) (p : a%3≠0) (u : j≤t) (b : k≤t)
    (e : columna a l t j i=columna a l t k n) : j=k ∧ i=n := by
  unfold columna at e
  have c := orden (unidad v p _ _) e
  have d := orden (unidad v p _ _) e.symm
  have r : j=k := by omega
  subst k
  have h := Nat.eq_of_mul_eq_mul_left (by positivity) e
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_left_cancel h)⟩

theorem coloca (u : l≤k) (w : s+k=l+t) (p : x<2*3^k)
    (r : 2^s*x≡a [MOD 3^l]) :
    ∃ j≤t, ∃ i<2*3^j, columna a l t j i=3^s*x := by
  refine ⟨k-l,by omega,x/3^l,?_,?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity),mul_assoc,←pow_add,Nat.sub_add_cancel u]
    exact p
  rw [columna,show t-(k-l)=s by omega,←unico r,mul_comm (x/3^l),Nat.mod_add_div]

end CodexBAvocetasCuantasColumnasTieneUnResto
#print axioms CodexBAvocetasCuantasColumnasTieneUnResto.total
#print axioms CodexBAvocetasCuantasColumnasTieneUnResto.orden
#print axioms CodexBAvocetasCuantasColumnasTieneUnResto.unicas
#print axioms CodexBAvocetasCuantasColumnasTieneUnResto.coloca
