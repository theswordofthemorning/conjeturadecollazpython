import CodexBAvocetasFilaDeUves

/- Codex B · R672 · Avocetas. Bloques fijos de longitud arbitraria alternan las parejas al unísono para siempre. También se puede elegir su fecha de arranque y su peso dentro del umbral anterior. -/
namespace CodexBAvocetasTramosQueAlternan
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasTramo (ofrece)
open CodexBDosRelojesExactosYLaPosicionDeLaRacha (techo)
open CodexBLaColaDePotenciasDeDos (PrimeraConPeso)
open CodexBElSaldoDeImparesAlLlegarAUno (par)
open CodexBAvocetasFilaDeUves
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Calendario (w h i : ℕ) :=
  PrimeraConPeso w (h+1) (V i) ∧
  (∀ d<h, ∀ k, ¬Exacta d i k) ∧
  (∀ n k, ¬Exacta (h+2*n+1) i k) ∧
  (∀ n k, (Libre (h+2*n) i k ↔ (w+n+k)%2=0) ∧
          (Exacta (h+2*n) i k ↔ (w+n+k)%2=0))

variable {i w h : ℕ}

theorem inicia (r : PrimeraConPeso w (h+1) (V i)) : Calendario w h i := by
  have t := r.1.1
  refine ⟨r,fun d g k b=>r.1.2 (d+1) (by omega) ((reloj ..).mp b).1,?_,?_⟩
  · intro n k b
    have a := ((reloj ..).mp b).1
    rw [show h+2*n+1+1=h+1+2*n+1 by omega,sumar,sumar,t,(par n).1,
      show iterar 1 1=2 by decide +kernel] at a
    omega
  intro n k
  have l : iterar (h+2*n+1) (V i)=1 := by
    rw [show h+2*n+1=h+1+2*n by omega,sumar,t,(par n).1]
  rw [←libre l,seleccion t,r.2]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem franjas (L : ℕ) :
    ∃ W C, ∀ w≥W, ∀ h, techo w C≤h+1 →
      ∃ j, 0<j ∧ j+L<2^h ∧ ∀ i≤L, Calendario w h (j+i) := by
  obtain ⟨W,C,b⟩ := ofrece (by decide : 0<18) 8 L
  refine ⟨W,C,fun w g h l=>?_⟩
  obtain ⟨j,p,f⟩ := b w g (h+1) l
  exact ⟨j,p,cabe (i:=j+L) (f L le_rfl).1.1,fun i v=>inicia (f i v)⟩

theorem repiten (L : ℕ) : ∃ j h, 0<j ∧ j+L<2^h ∧
    ∀ i≤L, ∀ n, (Libre (h+2*n) (j+i) 0 ↔ n%2=0) ∧
      (Libre (h+2*n) (j+i) 1 ↔ n%2=1) := by
  obtain ⟨W,C,b⟩ := franjas L
  let h := techo (2*W) C
  obtain ⟨j,p,l,t⟩ := b (2*W) (by omega) h (by unfold h;omega)
  refine ⟨j,h,p,l,fun i u n=>?_⟩
  have r := (t i u).2.2.2 n
  rw [(r 0).1,(r 1).1]
  omega

end CodexBAvocetasTramosQueAlternan
#print axioms CodexBAvocetasTramosQueAlternan.inicia
#print axioms CodexBAvocetasTramosQueAlternan.franjas
#print axioms CodexBAvocetasTramosQueAlternan.repiten
