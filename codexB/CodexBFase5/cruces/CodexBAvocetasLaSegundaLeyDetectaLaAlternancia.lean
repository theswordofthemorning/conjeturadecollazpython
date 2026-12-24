import CodexBAvocetasUnaFilaQueAlternaEnLasPotencias

/- Codex B · R948 · Avocetas. Para cada prefijo K, la fila de prueba sostiene una vuelta central perpetua. La identidad h(8r+5)=h(3r+2) la contradice en un índice explícito. -/
namespace CodexBAvocetasLaSegundaLeyDetectaLaAlternancia
open CodexBAvocetasUnaFilaConDosEscalas (h identidad primera)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasLaEleccionDeCincoBits (potencia)
variable {f g : Fila} {K x y r i j k n m D : ℕ}

open CodexBAvocetasUnaSegundaLeyDeLaFila (Primera Segunda Prefijo reales Fijo Central consecutivas)

open CodexBAvocetasUnaFilaQueAlternaEnLasPotencias (alterna Oscura lee central correcta primera)

theorem residuo (K : ℕ) : 2^(2*K+1)%3=2 := by
  induction K with
  | zero => decide
  | succ K ih =>
    rw [show 2*(K+1)+1=2*K+1+2 by omega,pow_add]
    omega

theorem excluida (p : x%3=2) (K : ℕ) : alterna K ((8*x-1)/3)=true := by
  by_contra t
  obtain ⟨i,j,b,_,_⟩ := (lee ..).mp (Bool.eq_false_iff.mpr t)
  cases i with
  | zero =>
    rw [pow_zero,one_mul] at b
    have := potencia j
    omega
  | succ i =>
    rw [pow_succ',mul_assoc] at b
    omega

theorem descarta (K : ℕ) : ¬Segunda (alterna K) := by
  intro h
  have a : alterna K (2^(2*K+1))=false :=
    (lee ..).mpr ⟨2*K+1,0,by simp,by omega,by omega⟩
  have b := CodexBAvocetasUnaSegundaLeyDeLaFila.mueve h (residuo K)
  rw [a,excluida (residuo K)] at b
  contradiction

theorem separa (K : ℕ) : ∃ g, Prefijo K g ∧ Primera g ∧ Central g ∧
    ¬∃ f, Respeta f ∧ h f=g := by
  refine ⟨alterna K,correcta K,primera K,central K,?_⟩
  rintro ⟨f,u,t⟩
  exact descarta K (t ▸ (reales u).2)

end CodexBAvocetasLaSegundaLeyDetectaLaAlternancia
#print axioms CodexBAvocetasLaSegundaLeyDetectaLaAlternancia.residuo
#print axioms CodexBAvocetasLaSegundaLeyDetectaLaAlternancia.excluida
#print axioms CodexBAvocetasLaSegundaLeyDetectaLaAlternancia.descarta
#print axioms CodexBAvocetasLaSegundaLeyDetectaLaAlternancia.separa
