import CodexBMenorAfin
import CodexBCertificadoMinimos

/- Codex B · Mínimo entre todos los socios afines con tiempo
   uniformemente acotado. Los dos primeros términos tienen, como
   enteros aislados, socios menores y llegan a 1. -/
namespace CodexBDosMinimosAfines
open Salidas CodexBMenorAfin CodexBCertificadoMinimos
open CodexBReduccionClasica CodexBCincoDescartes CodexBIdentidad

theorem siete : Minima 7 18 11 3 := by
  refine ⟨?_,todas.mpr corto.2⟩
  exact (identica (d:=1) (by decide : Odd (9:ℕ))).mpr (by decide +kernel)

theorem seis : Minima 94959 (9*2^65) 22812392 48 := by
  refine ⟨?_,todas.mpr largo.2⟩
  rw [mul_comm 9]
  exact (identica (d:=65) (by decide : Odd (9:ℕ))).mpr (by decide +kernel)

attribute [local irreducible] iterar Reinicios.peso T

theorem brazos (n : ℕ) : ∀ x ∈ [196+512*n,197+512*n,204+512*n,205+512*n],
    Descarta x (7+18*n) := by
  have t : iterar 1 (7+18*n)=11+3^3*n := by
    rw [show 18=2^1*9 by decide,CodexBFormaReducida.baja,corto.1]
  intro x h
  refine descarta (by omega) ?_ ((shortcut _ _).mpr ⟨9,1,?_⟩)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  rw [t]
  have d (u : ℕ) (e : CodexBPendientesImpares.forma 9 u 1=(11,27)) :
      iterar 9 (u+512*n)=11+3^3*n := by
    rw [show 512=2^9*1 by decide,CodexBFormaReducida.baja,e]
    rfl
  obtain ⟨a,b,c,d₀,_⟩ := CodexBReduccionClasica.cuatro
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact d _ a
  · exact d _ b
  · exact d _ c
  exact d _ d₀

theorem aislados : iterar 11 7=1 ∧ iterar 191 94959=1 := by decide +kernel

end CodexBDosMinimosAfines
#print axioms CodexBDosMinimosAfines.siete
#print axioms CodexBDosMinimosAfines.seis
#print axioms CodexBDosMinimosAfines.brazos
#print axioms CodexBDosMinimosAfines.aislados
