import CodexBAvocetasTablaDeLasDosReuniones

/- Codex B · R776 · Avocetas. En los cuatro pasos finales y con separación múltiplo de nueve sólo se emparejan 1, 10, 19 y 28. -/
namespace CodexBAvocetasUnSoloEmparejamientoLocal
open CodexBAvocetasRectasDeCuatroRelojes
open CodexBAvocetasComprobarElPaso
open CodexBAvocetasCopias (puntas)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasTablaDeLasDosReuniones (registra tabla)
open CodexBAvocetasCertificado (lectura toca)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Par (d : ℕ) (F : ℕ → ℕ) (p q : ℕ) := Cita d (F p) (F q)
def Dos (d : ℕ) (F : ℕ → ℕ) :=
  (Par d F 0 1 ∧ Par d F 2 3) ∨ (Par d F 0 2 ∧ Par d F 1 3) ∨ (Par d F 0 3 ∧ Par d F 1 2)
def fila (x C : ℕ) (p : ℕ) := x+C*p

variable {x C : ℕ}

theorem nueve (l : x<C) (u : C%9=0) (h : Dos 4 (fila x C)) : C≤9 := by
  by_contra! a
  obtain ⟨r,b,z,v,X,Z,e,t⟩ := descompone l
  subst x C
  obtain ⟨i,j,k⟩ := tabla r b z v
  simp only [Dos,Par,fila,mul_zero,add_zero] at h
  rcases h with ⟨g,f⟩|⟨g,f⟩|⟨g,f⟩
  · exact Bool.noConfusion (i.symm.trans (registra g f a u))
  · exact Bool.noConfusion (j.symm.trans (registra g f a u))
  exact Bool.noConfusion (k.symm.trans (registra g f a u))

theorem pequeno : ∀ x<9, 0<x → (Dos 4 (fila x 9) ↔ x=1) := by
  simp only [Dos,Par,←lectura]
  decide +kernel

theorem unico (b : 0<x) (l : x<C) (u : C%9=0) :
    Dos 4 (fila x C) ↔ x=1 ∧ C=9 := by
  constructor
  · intro h
    have v := nueve l u h
    have z : C=9 := by omega
    subst C
    exact ⟨(pequeno _ l b).mp h,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact (pequeno 1 (by decide) (by decide)).mpr rfl

end CodexBAvocetasUnSoloEmparejamientoLocal
#print axioms CodexBAvocetasUnSoloEmparejamientoLocal.nueve
#print axioms CodexBAvocetasUnSoloEmparejamientoLocal.pequeno
#print axioms CodexBAvocetasUnSoloEmparejamientoLocal.unico
