import CodexBAvocetasLosVerticesDelArbol

/- Codex B · R988 · Avocetas. La igualdad en todas las aristas equivale a la constancia en la progresión completa, para cualquier etiqueta binaria, sin leyes del atajo. -/
namespace CodexBAvocetasElArbolDeUnaProgresion
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasLaPosicionDistinta (tres)
open CodexBAvocetasLasColumnasDeUnSoloResto (residuo columna resto unico unidad cabe)
open CodexBAvocetasCuantasColumnasTieneUnResto (total unicas coloca)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasUnTestEnUnSoloResto (prueba lee)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s t q : ℕ} {f g : Fila}
open CodexBAvocetasLosVerticesDelArbol (Aristas Vertices baja de_vertices misma)
theorem al_par (u : s+j=t) (h : Aristas g a l t) (p : x<3*3^(l+j))
    (m : 2^s*x≡a [MOD 3^l]) :
    ∃ y<3^(l+j), 2^(s+1)*y≡a [MOD 3^l] ∧ g (2^s*x)=g (2^(s+1)*y) := by
  let D := 3^(l+j)
  let r := x%D
  have b : r<D := Nat.mod_lt _ (by unfold D;positivity)
  have o : D%2=1 := impar_D _
  have w : ∃ y<D, 2*y≡x [MOD D] := by
    by_cases d : r%2=0
    · refine ⟨r/2,by omega,?_⟩
      rw [show 2*(r/2)=r by omega]
      unfold r Nat.ModEq
      rw [Nat.mod_mod]
    refine ⟨(r+D)/2,by omega,?_⟩
    rw [show 2*((r+D)/2)=r+D by omega]
    unfold r Nat.ModEq
    rw [Nat.add_mod_right,Nat.mod_mod]
  obtain ⟨y,v,e⟩ := w
  have d : 3^l∣D := pow_dvd_pow _ (by omega : l≤l+j)
  have q := ((e.of_dvd d).mul_left _).trans m
  refine ⟨y,v,?_,?_⟩
  · rw [pow_succ,mul_assoc]
    exact q
  have z := misma u h (by change 2*y<3*D;omega) q
  rw [show 2*y%3^(l+j)=x%3^(l+j) from e] at z
  rw [pow_succ,mul_assoc]
  exact (misma u h p m).trans z.symm

theorem compara (u : s+j=t) (h : Aristas g a l t)
    (p : x<3*3^(l+j)) (m : 2^s*x≡a [MOD 3^l]) (q : y<3*3^(l+j)) (r : 2^s*y≡a [MOD 3^l]) :
    g (2^s*x)=g (2^s*y) := by
  induction j generalizing s x y with
  | zero => rw [misma u h p m,misma u h q r,add_zero,unico m,unico r]
  | succ j ih =>
    obtain ⟨z,c,b,e⟩ := al_par u h p m
    obtain ⟨v,a,d,l⟩ := al_par u h q r
    rw [Nat.add_succ,pow_succ'] at c a
    exact e.trans ((ih (by omega) c b a d).trans l.symm)

theorem arbol : Aristas g a l t ↔ Vertices g a l t := by
  refine ⟨?_,de_vertices⟩
  intro h x p u y q v
  have g := compara (Nat.zero_add t) h p (by rw [pow_zero,one_mul];exact u)
    q (by rw [pow_zero,one_mul];exact v)
  simpa only [pow_zero,one_mul] using g

end CodexBAvocetasElArbolDeUnaProgresion
#print axioms CodexBAvocetasElArbolDeUnaProgresion.al_par
#print axioms CodexBAvocetasElArbolDeUnaProgresion.compara
#print axioms CodexBAvocetasElArbolDeUnaProgresion.arbol
