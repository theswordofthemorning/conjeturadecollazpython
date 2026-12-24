import CodexBAvocetasCualquierPrefijoTernario

/- Codex B · R987 · Avocetas. En el grupo s se sacan de los dos extremos s factores de tres y se cambian por factores de dos. Así se obtienen las aristas dentro de una única progresión. -/
namespace CodexBAvocetasLosVerticesDelArbol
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
def Aristas (g : Fila) (a l t : ℕ) :=
  ∀ s j, s+j=t → ∀ x<2*3^(l+j), 2^s*x≡a [MOD 3^l] →
    g (2^s*x)=g (2^s*(x+3^(l+j)))

def Vertices (g : Fila) (a l t : ℕ) :=
  ∀ x<3*3^(l+t), x≡a [MOD 3^l] → ∀ y<3*3^(l+t), y≡a [MOD 3^l] → g x=g y

theorem baja (u : s+j=t) (p : x<3*3^(l+j)) : 2^s*x<3*3^(l+t) := by
  apply (Nat.mul_lt_mul_of_pos_left p (by positivity : 0<2^s)).trans_le
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) s)).trans_eq
  rw [show l+t=s+(l+j) by omega,pow_add 3 s (l+j)]
  ring

theorem de_vertices (h : Vertices g a l t) : Aristas g a l t := by
  intro s j u x p m
  have d : 3^l∣3^(l+j) := pow_dvd_pow _ (by omega)
  apply h _ (baja u (by omega)) m _ (baja u (by omega))
  exact ((show x+3^(l+j)≡x [MOD 3^(l+j)] from Nat.add_mod_right _ _).of_dvd d
    |>.mul_left _).trans m

theorem misma (u : s+j=t) (h : Aristas g a l t) (p : x<3*3^(l+j))
    (m : 2^s*x≡a [MOD 3^l]) : g (2^s*x)=g (2^s*(x%3^(l+j))) := by
  let y := x%3^(l+j)
  have q : y<3^(l+j) := Nat.mod_lt _ (by positivity)
  have b : x≡y [MOD 3^(l+j)] := by unfold y Nat.ModEq;rw [Nat.mod_mod]
  have d : 3^l∣3^(l+j) := pow_dvd_pow _ (by omega)
  have r := ((b.symm.of_dvd d).mul_left _).trans m
  have v := h _ _ u y (by omega) r
  have z := h _ _ u (y+3^(l+j)) (by omega)
    (((show y+3^(l+j)≡y [MOD 3^(l+j)] from Nat.add_mod_right _ _).of_dvd d
      |>.mul_left _).trans r)
  change g (2^s*x)=g (2^s*y)
  rcases tres q p b with e|e|e
  · exact congrArg (fun i=>g (2^s*i)) e
  · exact (congrArg (fun i=>g (2^s*i)) e).trans v.symm
  have w : x=y+3^(l+j)+3^(l+j) := by omega
  exact (congrArg (fun i=>g (2^s*i)) w).trans (v.trans z).symm

end CodexBAvocetasLosVerticesDelArbol
#print axioms CodexBAvocetasLosVerticesDelArbol.baja
#print axioms CodexBAvocetasLosVerticesDelArbol.de_vertices
#print axioms CodexBAvocetasLosVerticesDelArbol.misma
