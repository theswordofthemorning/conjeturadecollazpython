import CodexBUnaCimaPorValle

/- Codex B · R208. Por cada alto que acaba en 3 módulo 8
   existe otro alto que vale el triple. Desembocan en el mismo
   índice exacto. El mayor de los dos valles ya tiene un socio
   más pequeño. -/
namespace CodexBCimasGemelas
open CodexBAntesDeDosImpares (toma sigue valor par)
open CodexBVallesYAltos (Valle Alto)
open CodexBCancelaLaSubida (normal)
open CodexBDocePuentes (Puente extremos conserva)
open CodexBInicioDeUnaSubida (Entra)
open CodexBCuatroFormulasParaTodos (uno tres)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {k m n i j x y : ℕ}
set_option maxHeartbeats 1600000

theorem doble (p : 0<x) : toma (2*x)=toma x := by
  rw [par (by omega) (by omega),show 2*x/2=x by omega]

theorem gemela (e : k%8=3) : Alto (3*k) ∧ sigue (3*k)=sigue k := by
  obtain ⟨t,rfl⟩ := (show ∃ t,k=8*t+3 from ⟨k/8,by omega⟩)
  constructor
  · unfold Alto Entra CodexBVallesYAltos.Sube;omega
  rw [show 3*(8*t+3)=4*(6*t+2)+1 by omega,uno,tres,show 9*(6*t+2)+2=2*(27*t+10) by omega,
      doble (by omega)]

theorem pareja (h : Alto k) (e : k%8=3) :
    normal k≠normal (3*k) ∧ Puente (normal k) (normal (sigue k)) ∧
    Puente (normal (3*k)) (normal (sigue k)) ∧
    Identicos (valor (normal k)) (valor (normal (3*k))) := by
  obtain ⟨p,t⟩ := gemela e
  have a : Puente (normal k) (normal (sigue k)) := ⟨k,h,rfl,rfl⟩
  have b : Puente (normal (3*k)) (normal (sigue k)) := ⟨_,p,rfl,by rw [t]⟩
  refine ⟨fun v=>?_,a,b,identicos_trans (conserva a) (identicos_symm (conserva b))⟩
  have := CodexBUnaCimaPorValle.inyectiva h p v
  omega

def Doble (r s : ℕ) := ∃ k, Alto k ∧ k%4=1 ∧ normal (sigue k)=s ∧
  (normal k=r ∨ (k%24=9 ∧ Alto (k/3) ∧ normal (k/3)=r))

theorem ocho : ((Finset.range 72).filter fun k=>Alto k ∧ k%4=1).card=8 := by decide +kernel

theorem misma_red : Puente x y ↔ Doble x y := by
  constructor
  · rintro ⟨k,h,rfl,rfl⟩
    by_cases e : k%8=3
    · obtain ⟨a,s⟩ := gemela e
      exact ⟨_,a,by omega,by rw [s],.inr ⟨by omega,by rw [show 3*k/3=k by omega];exact h,
        by rw [show 3*k/3=k by omega]⟩⟩
    have k₀ := h.2
    unfold CodexBVallesYAltos.Sube at k₀
    exact ⟨_,h,by omega,rfl,.inl rfl⟩
  rintro ⟨k,h,_,rfl,g|⟨a,v,g⟩⟩
  · exact ⟨_,h,g,rfl⟩
  have t := (gemela (show k/3%8=3 by omega)).2
  rw [show 3*(k/3)=k by omega] at t
  exact ⟨_,v,g,by rw [t]⟩

end CodexBCimasGemelas
#print axioms CodexBCimasGemelas.gemela
#print axioms CodexBCimasGemelas.pareja
#print axioms CodexBCimasGemelas.ocho
#print axioms CodexBCimasGemelas.misma_red
