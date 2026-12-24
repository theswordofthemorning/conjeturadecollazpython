import CodexBAvocetasLaClasificacionYUnaCuarta

/- Codex B · R792 · Avocetas. Basta descartar cuartas familias a partir de cualquier altura. Una sola excepción fuera de las tres clases obliga a excepciones en alturas arbitrarias. -/
namespace CodexBAvocetasOSiempreExcepciones
open CodexBAvocetasLaClasificacionYUnaCuarta
open CodexBAvocetasLasTresFormasEnLaV (Formas)
open CodexBAvocetasLaPruebaFinitaPorVentana (tabla correcto)
open CodexBAvocetasLaPreguntaPorUnCuartoOrigen (Completa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def SoloTres := ∀ d i, i<2^d → (Empareja d i ↔ Formas d i)

theorem acota {m : ℕ}
    (f : ∀ d≤9*m+50, ∀ i, 0 < i → ¬Cuarta d i) : tabla m=true := by
  apply (correcto m).mpr
  intro K h w x e
  by_contra! t
  obtain ⟨d,_,z,i,l,g⟩ := cuarta e t 0
  exact f d (by omega) i l g

theorem exacta : SoloTres ↔ ∀ K, tabla K=true := by
  constructor
  · intro f K
    apply acota
    rintro d _ i _ ⟨t,a,b⟩
    exact b ((f d i t).mp a)
  exact fun f d _ t=>tres t (f (d+1))

theorem arbitrarias : ¬SoloTres ↔ ∀ H, ∃ d≥H, ∃ i, 0 < i ∧ Cuarta d i := by
  constructor
  · intro u H
    rw [exacta] at u
    push Not at u
    obtain ⟨K,h⟩ := u
    rw [ne_eq,correcto,Completa] at h
    push Not at h
    obtain ⟨k,_,w,x,e,g⟩ := h
    obtain ⟨d,l,_,i,f⟩ := cuarta e g H
    exact ⟨d,l,i,f⟩
  intro g h
  obtain ⟨d,_,i,_,t,a,b⟩ := g 0
  exact b ((h d i t).mp a)

end CodexBAvocetasOSiempreExcepciones
#print axioms CodexBAvocetasOSiempreExcepciones.acota
#print axioms CodexBAvocetasOSiempreExcepciones.exacta
#print axioms CodexBAvocetasOSiempreExcepciones.arbitrarias
