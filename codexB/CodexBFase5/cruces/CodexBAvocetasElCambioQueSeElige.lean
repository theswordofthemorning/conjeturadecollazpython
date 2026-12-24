import CodexBAvocetasLaPosicionDistinta

/- Codex B · R968 · Avocetas. Todo cambio de numerador unitario da una posición distinta. En sentido inverso se elige una pareja activa, incluida la decisión en el piso intermedio. -/
namespace CodexBAvocetasElCambioQueSeElige
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBVentanaTernaria (largo periodo potencia)
open CodexBAvocetasElOrdenCompletoDelDos (divide_orden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s : ℕ} {f g : Fila}
open CodexBAvocetasLaPosicionDistinta (Punto Distinta Sale tres una)
def par (B z : ℕ) := if 2*z≤3*B then z else z-B

theorem crea (u : 3∣B) (v : x%3≠0) (l : x<2*B)
    (d : h f (c*x)≠h f (c*(x+B))) :
    ∃ z, Distinta f c B z ∧ z≡x [MOD B] := by
  by_cases a : x<B
  · exact una u a v (Or.inl d)
  have e : x-B+B=x := by omega
  have m : x-B≡x [MOD B] :=
    (show x-B+B≡x-B [MOD B] from Nat.add_mod_right _ _).symm.trans
      (by rw [e])
  rw [←e] at d
  rw [show x-B+B+B=x-B+2*B by omega] at d
  obtain ⟨z,p,q⟩ := una (f:=f) (c:=c) u (by omega : x-B<B) (by omega) (Or.inr d)
  exact ⟨z,p,q.trans m⟩

theorem interior (u : 3∣B) (p : Punto B z) :
    0<par B z ∧ par B z<2*B ∧ par B z%3≠0 := by
  unfold Punto at p
  unfold par
  split <;> omega

theorem activa (u : 3∣B) (p : Distinta f c B z) :
    h f (c*par B z)≠h f (c*(par B z+B)) := by
  obtain ⟨⟨l,q⟩,t⟩ := p
  unfold par
  split
  · exact (t _ ⟨by omega,by omega⟩ (Nat.add_mod_right _ _) (by omega)).symm
  have e : z-B+B=z := by omega
  rw [e]
  exact t _ ⟨by omega,by omega⟩
    ((show z-B+B≡z-B [MOD B] from Nat.add_mod_right _ _).symm.trans (by rw [e]))
    (by omega)

theorem sale (p : Sale f c B z) :
    ∃ y, Distinta f c (3*B) y ∧ y≡z [MOD B] := by
  obtain ⟨r,⟨l,q⟩,t,_,d⟩ := p
  obtain ⟨y,v,g⟩ := crea (dvd_mul_right _ _) q (by omega : r<2*(3*B)) d
  exact ⟨y,v,(g.of_mul_left 3).trans t⟩

end CodexBAvocetasElCambioQueSeElige
#print axioms CodexBAvocetasElCambioQueSeElige.crea
#print axioms CodexBAvocetasElCambioQueSeElige.interior
#print axioms CodexBAvocetasElCambioQueSeElige.activa
#print axioms CodexBAvocetasElCambioQueSeElige.sale
