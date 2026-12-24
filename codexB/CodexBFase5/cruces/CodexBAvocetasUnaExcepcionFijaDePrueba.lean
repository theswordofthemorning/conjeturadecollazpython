import CodexBAvocetasUnaSegundaLeyDeLaFila

/- Codex B · R946 · Avocetas. Una fila con una única excepción en 24K+7 cumple las dos primeras leyes y sostiene la regla cero después de cualquier prefijo prescrito. Una tercera ley del atajo elimina esa fila. -/
namespace CodexBAvocetasUnaExcepcionFijaDePrueba
open CodexBAvocetasUnaFilaConDosEscalas (h identidad primera)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasLaEleccionDeCincoBits (potencia)
variable {f g : Fila} {K x y r i j k n m D : ℕ}

open CodexBAvocetasUnaSegundaLeyDeLaFila (Primera Segunda Prefijo reales Fijo Central consecutivas)

def Tercera (g : Fila) := ∀ x>0, g (64*x-7)=g x
def sola (K : ℕ) : Fila := fun x=>decide (x≠24*K+7)

theorem salida (u : Respeta f) (p : 0<x) : h f x=f (9*x-1) := by
  unfold h
  rw [impar u (by omega : (6*x-1)%2=1),show (3*(6*x-1)+1)/2=9*x-1 by omega]

theorem tercera (u : Respeta f) : Tercera (h f) := by
  intro x p
  rw [salida u (by omega : 0<64*x-7),salida u p,
    show 9*(64*x-7)-1=2^6*(9*x-1) by omega]
  exact CodexBAvocetasReducirTodoElPeriodo.doble u 6 _

theorem pasa (K : ℕ) : Prefijo K (sola K) ∧ Primera (sola K) ∧ Segunda (sola K) := by
  unfold Prefijo Primera Segunda sola
  simp only [decide_eq_true_eq,decide_eq_decide]
  exact ⟨by intros;omega,by intros;omega,by intros;omega⟩

theorem ancla (K : ℕ) : Fijo (sola K) (24*K+7) := by
  refine ⟨by omega,24*K+7,fun w p=>?_⟩
  have b := Nat.lt_pow_self (by decide : 1<3) (n:=w)
  refine ⟨by omega,?_⟩
  simp [sola]

theorem descarta (K : ℕ) : ¬Tercera (sola K) := by
  intro h
  have b := h (24*K+7) (by omega)
  have a : 64*(24*K+7)-7≠24*K+7 := by omega
  simp [sola,a] at b

theorem separa (K : ℕ) : ∃ g, Prefijo K g ∧ Primera g ∧ Segunda g ∧
    (∃ x, Fijo g x) ∧ ¬∃ f, Respeta f ∧ h f=g := by
  obtain ⟨a,b,c⟩ := pasa K
  refine ⟨sola K,a,b,c,⟨_,ancla K⟩,?_⟩
  rintro ⟨f,u,t⟩
  exact descarta K (t ▸ tercera u)

end CodexBAvocetasUnaExcepcionFijaDePrueba
#print axioms CodexBAvocetasUnaExcepcionFijaDePrueba.salida
#print axioms CodexBAvocetasUnaExcepcionFijaDePrueba.tercera
#print axioms CodexBAvocetasUnaExcepcionFijaDePrueba.pasa
#print axioms CodexBAvocetasUnaExcepcionFijaDePrueba.ancla
#print axioms CodexBAvocetasUnaExcepcionFijaDePrueba.descarta
#print axioms CodexBAvocetasUnaExcepcionFijaDePrueba.separa
