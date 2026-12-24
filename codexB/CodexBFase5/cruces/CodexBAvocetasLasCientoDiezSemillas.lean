import CodexBAvocetasDosSemillasDePotencias

/- Codex B · R805 · Avocetas. Dos semillas de peso cero y ciento ocho de peso dos generan emparejamientos auténticos. Una excepción fuera de ellas se repetiría. -/
namespace CodexBAvocetasLasCientoDiezSemillas
open CodexBAvocetasElCodigoCompletoDeLosDosImpares (Codigo par todas)
open CodexBAvocetasDosSemillasDePotencias (indice potencia)
open CodexBAvocetasLasTresFormasEnLaV (Formas)
open CodexBAvocetasLaClasificacionYUnaCuarta (Empareja Cuarta siempre tres)
open CodexBAvocetasLaPruebaFinitaPorVentana (tabla)
open CodexBAvocetasCuentaDeUnaFibra (primero)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaCuartaSeRepite (repite)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Generada (d i : ℕ) :=
  (∃ t, (d=6*t+1 ∨ d=6*t+2) ∧ i=indice t) ∨ ∃ z : Codigo, d=(par z).1+2 ∧ i=(par z).2

theorem exacta (d i : ℕ) : Formas d i ↔ Generada d i := by
  rw [Formas,potencia,potencia,Generada]
  constructor
  · rintro (⟨t,l,r⟩|⟨t,l,r⟩|⟨l,u⟩)
    · exact Or.inl ⟨t,by omega,r⟩
    · exact Or.inl ⟨t,by omega,r⟩
    have w : 2≤d-1 := u.2 ▸ (pocos (d-1) (V i))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2≤d by omega)
    rw [show j+2-1=j+1 by omega,←primero,todas] at u
    obtain ⟨z,e⟩ := u
    exact Or.inr ⟨z,by rw [e],by rw [e]⟩
  rintro (⟨t,h,r⟩|⟨z,rfl,rfl⟩)
  · rcases h with e|e
    · exact Or.inr (Or.inl ⟨t,by omega,r⟩)
    exact Or.inl ⟨t,by omega,r⟩
  right
  right
  refine ⟨by omega,?_⟩
  rw [show (par z).1+2-1=(par z).1+1 by omega,←primero,todas]
  exact ⟨z,rfl⟩

theorem alcanza {d i : ℕ} (l : i<2^d) (h : Generada d i) : Empareja d i :=
  siempre l ((exacta ..).mpr h)

theorem clasifica {d i : ℕ} (l : i<2^d) (h : tabla (d+1)=true) :
    Empareja d i ↔ Generada d i := (tres l h).trans (exacta ..)

theorem se_repite {j i : ℕ} (l : i<2^(j+2)) (h : Empareja (j+2) i)
    (u : ¬Generada (j+2) i) (t : ℕ) :
    ∃ b, b<2^(j+6*t+2) ∧ Empareja (j+6*t+2) b ∧ ¬Generada (j+6*t+2) b := by
  obtain ⟨b,a,e,v⟩ := repite (j:=j) (i:=i) ⟨l,h,fun x=>u ((exacta ..).mp x)⟩ t
  exact ⟨b,a,e,fun t=>v ((exacta ..).mpr t)⟩

end CodexBAvocetasLasCientoDiezSemillas
#print axioms CodexBAvocetasLasCientoDiezSemillas.exacta
#print axioms CodexBAvocetasLasCientoDiezSemillas.alcanza
#print axioms CodexBAvocetasLasCientoDiezSemillas.clasifica
#print axioms CodexBAvocetasLasCientoDiezSemillas.se_repite
