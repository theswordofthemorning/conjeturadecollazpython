import CodexBAvocetasLaCitaYLosPesosDanLaReglaEnLaEsquina

/- Codex B · R2106 · Avocetas. Se puede consumir exactamente una cifra
ternaria en cuatro pasos inversos como máximo y quedar de nuevo
fuera de los múltiplos de tres. -/
namespace CodexBAvocetasUnaEntradaImparPorCadaTritoImpuesto
open Salidas (iterar T sumar)
open Reinicios (peso)
open Cota (sumaPeso)

set_option maxHeartbeats 1600000

variable {z c a : ℕ}

theorem tabla (h : z%3≠0) :
    ∃a≤4,∃c,0<c ∧ c%3≠0 ∧ iterar a c=z ∧ peso a c=1 := by
  have e : z%9=1 ∨ z%9=2 ∨ z%9=4 ∨ z%9=5 ∨ z%9=7 ∨ z%9=8 := by omega
  rcases e with e|e|e|e|e|e
  · refine ⟨2,by decide,(4*z-1)/3,by omega,by omega,?_⟩
    simp only [iterar,peso,T]
    split_ifs <;> omega
  · refine ⟨1,by decide,(2*z-1)/3,by omega,by omega,?_⟩
    simp only [iterar,peso,T]
    split_ifs <;> omega
  · refine ⟨2,by decide,(4*z-1)/3,by omega,by omega,?_⟩
    simp only [iterar,peso,T]
    split_ifs <;> omega
  · refine ⟨3,by decide,(8*z-1)/3,by omega,by omega,?_⟩
    simp only [iterar,peso,T]
    split_ifs <;> omega
  · refine ⟨4,by decide,(16*z-1)/3,by omega,by omega,?_⟩
    simp only [iterar,peso,T]
    split_ifs <;> omega
  · refine ⟨1,by decide,(2*z-1)/3,by omega,by omega,?_⟩
    simp only [iterar,peso,T]
    split_ifs <;> omega

theorem inversa (h : z%3≠0) (P : ℕ) :
    ∃k≤4*P,∃y,0<y ∧ y%3≠0 ∧ iterar k y=z ∧ peso k y=P := by
  induction P with
  | zero => exact ⟨0,by omega,z,by omega,h,rfl,rfl⟩
  | succ P ih =>
    obtain ⟨k,l,y,_,t,e,p⟩ := ih
    obtain ⟨b,f,x,r,w,g,u⟩ := tabla t
    exact ⟨b+k,by omega,x,r,w,by rw [sumar,g,e],by rw [sumaPeso,g,u,p];omega⟩

end CodexBAvocetasUnaEntradaImparPorCadaTritoImpuesto
#print axioms CodexBAvocetasUnaEntradaImparPorCadaTritoImpuesto.tabla
#print axioms CodexBAvocetasUnaEntradaImparPorCadaTritoImpuesto.inversa
