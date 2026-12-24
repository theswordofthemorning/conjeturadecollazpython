import CodexBAvocetasLasComparacionesRotas

/- Codex B · R962 · Avocetas. Si dos índices son iguales al multiplicarlos por 3 elevado a k módulo D y sus bits difieren, alguna comparación rota aparece en los k pasos o en el extremo. -/
namespace CodexBAvocetasElRastroDeUnFallo
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad)
open CodexBAvocetasSeisRestosYUnaVuelta (indice lee codigo)
open CodexBAvocetasUnaVueltaEnLosRestosUno (ajenos ajeno impar_D)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z r n D P k w i j e a b M : ℕ} {f : Fila}
open CodexBAvocetasLasComparacionesRotas (rotas limpio rota todos par)
def Toca (D k x : ℕ) (f : Fila) :=
  ∃ i≤k, ∃ z∈rotas D f, 3^i*x≡2^i*z [MOD D]

theorem libre (t : ¬Toca D k x f) (p : i≤k) (c : 3^i*x≡2^i*y [MOD D]) :
    limpio D y f := by
  intro z a b
  exact t ⟨i,p,z,a,c.trans (b.mul_left _)⟩

theorem avanza (u : Respeta f) (o : D%2=1) (p : 0<x) (c : x≤3*D)
    (t : ¬Toca D k x f) (b : i≤k) :
    ∃ y, 0<y ∧ y≤3*D ∧ h f x=h f y ∧ 3^i*x≡2^i*y [MOD D] := by
  induction i with
  | zero => exact ⟨x,p,c,rfl,by rw [pow_zero,pow_zero]⟩
  | succ i ih =>
    obtain ⟨y,a,d,v,l⟩ := ih (by omega)
    obtain ⟨z,r,s,g⟩ := par o a d
    refine ⟨3*z,by omega,by omega,?_,?_⟩
    · exact v.trans ((todos (libre t (by omega) l) a (by omega) d (by omega) g).trans
        (identidad u r))
    have h := (l.trans (g.mul_left _)).mul_left 3
    rwa [←mul_assoc,←pow_succ',show 3*(2^i*(2*z))=2^(i+1)*(3*z) by ring] at h

theorem origen (u : Respeta f) (p : 0<x) (q : 0<y) (a : x≤3*3^w) (b : y≤3*3^w)
    (m : 3^k*x≡3^k*y [MOD 3^w]) (d : h f x≠h f y) :
    Toca (3^w) k x f ∨ Toca (3^w) k y f := by
  by_contra! s
  obtain ⟨z,j,l,v,e⟩ := avanza u (impar_D _) p a s.1 le_rfl
  obtain ⟨r,i,g,n,t⟩ := avanza u (impar_D _) q b s.2 le_rfl
  have c := (e.symm.trans (m.trans t)).cancel_left_of_coprime (dos_potencias _ _)
  exact d (v.trans ((todos (libre s.1 le_rfl e) j i l g c).trans n.symm))

end CodexBAvocetasElRastroDeUnFallo
#print axioms CodexBAvocetasElRastroDeUnFallo.libre
#print axioms CodexBAvocetasElRastroDeUnFallo.avanza
#print axioms CodexBAvocetasElRastroDeUnFallo.origen
