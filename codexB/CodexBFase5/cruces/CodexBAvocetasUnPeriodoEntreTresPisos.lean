import CodexBAvocetasUnaFilaConDosEscalas

/- Codex B · R924 · Avocetas. Si h coincide a distancia D desde 1 hasta 2D, cada índice entre 1 y 3D se representa por un par entre 2 y 2D con el mismo bit. El paso de dos a tres gana un trito. -/
namespace CodexBAvocetasUnPeriodoEntreTresPisos
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (Collatz LlegaA1)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c x y z r n m i j k w D : ℕ} {f : Fila}

open CodexBAvocetasUnaFilaConDosEscalas (h Igual seis identidad primera intervalo inversa)

def Periodo (D : ℕ) (f : Fila) := ∀ x, 0<x → x≤2*D → h f x=h f (x+D)

theorem reduce (t : Periodo D f) (p : 0<x) (c : x≤3*D) :
    ∃ y, 0<y ∧ y≤D ∧ x≡y [MOD D] ∧ h f x=h f y := by
  by_cases a : x≤D
  · exact ⟨x,p,a,Nat.ModEq.refl _,rfl⟩
  have b : x≡x-D [MOD D] := by
    conv => lhs;rw [show x=D+(x-D) by omega]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl D)).add_right (x-D)
  have l := t (x-D) (by omega) (by omega)
  rw [show x-D+D=x by omega] at l
  by_cases r : x≤2*D
  · exact ⟨x-D,by omega,by omega,b,l.symm⟩
  have e : x-D≡x-2*D [MOD D] := by
    rw [show x-D=D+(x-2*D) by omega]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl D)).add_right (x-2*D)
  have g := t (x-2*D) (by omega) (by omega)
  rw [show x-2*D+D=x-D by omega] at g
  exact ⟨x-2*D,by omega,by omega,b.trans e,l.symm.trans g.symm⟩

theorem al_par (t : Periodo D f) (o : D%2=1) (p : 0<x) (c : x≤3*D) :
    ∃ y, 0<y ∧ y≤D ∧ x≡2*y [MOD D] ∧ h f x=h f (2*y) := by
  obtain ⟨a,v,l,r,e⟩ := reduce t p c
  by_cases g : a%2=0
  · refine ⟨a/2,by omega,by omega,?_⟩
    rw [show 2*(a/2)=a by omega]
    exact ⟨r,e⟩
  refine ⟨(a+D)/2,by omega,by omega,?_⟩
  rw [show 2*((a+D)/2)=a+D by omega]
  refine ⟨r.trans ?_,e.trans (t a v (by omega))⟩
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl D)).symm.add_left a

theorem sube (u : Respeta f) (t : Periodo (3^w) f) (p : 0<x) (c : x≤3*3^w) (v : k≤w) :
    ∃ y, 0<y ∧ y≤3*3^w ∧ 3^k∣y ∧ h f x=h f y := by
  induction k with
  | zero => exact ⟨x,p,c,by simp,rfl⟩
  | succ k ih =>
    obtain ⟨y,a,b,r,e⟩ := ih (by omega)
    obtain ⟨z,q,l,g,s⟩ := al_par t (CodexBAvocetasUnaVueltaEnLosRestosUno.impar_D _) a b
    have j := g.of_dvd (pow_dvd_pow 3 (by omega : k≤w))
    have d : 3^k∣2*z := Nat.modEq_zero_iff_dvd.mp (j.symm.trans (Nat.modEq_zero_iff_dvd.mpr r))
    have m : 3^k∣z := ((show Nat.Coprime 3 2 by decide).pow_left k).dvd_of_dvd_mul_left d
    refine ⟨3*z,by omega,by omega,?_,e.trans (s.trans (identidad u q))⟩
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ m

end CodexBAvocetasUnPeriodoEntreTresPisos
#print axioms CodexBAvocetasUnPeriodoEntreTresPisos.reduce
#print axioms CodexBAvocetasUnPeriodoEntreTresPisos.al_par
#print axioms CodexBAvocetasUnPeriodoEntreTresPisos.sube
