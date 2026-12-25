import CodexBAvocetasUnaPruebaFinitaParaCualquierCola

/- Codex B · R2148 · Avocetas. Un árbol ternario de profundidad
acotada decide la cobertura eventual con n reglas. Todo coste
positivo que devuelve viene con una cubierta y es impar. -/
namespace CodexBAvocetasUnArbolFinitoParaUnNumeroDadoDeReglas
open CodexBAvocetasSepararUnCatalogoEnTresListas (Cubre positivo sitio Alguna)
open CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas (exacta una junta)
open CodexBAvocetasUnaPruebaFinitaParaCualquierCola (prueba verifica)

set_option maxHeartbeats 1800000

def suma (a b c : ℕ) := if a=0 ∨ b=0 ∨ c=0 then 0 else a+b+c

def coste : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,x,D,U => if prueba x D U then 1 else 0
  | m+1,x,D,U => if prueba x D U then 1 else
    suma (coste m (sitio x D U 0) D (U+1)) (coste m (sitio x D U 1) D (U+1))
      (coste m (sitio x D U 2) D (U+1))

variable {x D U n m a b c : ℕ}

theorem mas (h : Cubre x D U a) (l : a≤b) : Cubre x D U b := by
  obtain ⟨L,p,t⟩ := h
  exact ⟨L,p.trans l,t⟩

theorem correcto (u : 0<U) (g : 0<coste m x D U) :
    Cubre x D U (coste m x D U) ∧ coste m x D U%2=1 := by
  induction m generalizing x U with
  | zero =>
    rw [coste] at g ⊢
    split at g <;> rename_i h
    · rw [ite_eq_left h]
      exact ⟨una ((verifica u).mp h) g,rfl⟩
    omega
  | succ m ih =>
    rw [coste] at g ⊢
    by_cases h : prueba x D U=true
    · rw [ite_eq_left h]
      exact ⟨una ((verifica u).mp h) (by decide),rfl⟩
    rw [ite_eq_right h,suma] at g ⊢
    split at g <;> rename_i t
    · omega
    rw [ite_eq_right t]
    have f (r : ℕ) (l : r<3) :=
      ih (x:=sitio x D U r) (U:=U+1) (by omega) (by interval_cases r <;> omega)
    obtain ⟨p,q⟩ := f 0 (by decide)
    obtain ⟨a,b⟩ := f 1 (by decide)
    obtain ⟨c,d⟩ := f 2 (by decide)
    exact ⟨junta le_rfl p a c,by omega⟩

theorem completo (u : 0<U) (g : Cubre x D U n) (l : n≤2*m+2) :
    0<coste m x D U ∧ coste m x D U≤n := by
  induction m generalizing x U n with
  | zero =>
    rw [coste]
    obtain ⟨a,e|⟨i,j,k,w,p,q,r⟩⟩ := exacta.mp g
    · rw [ite_eq_left ((verifica u).mpr e)]
      omega
    have := positivo p
    have := positivo q
    have := positivo r
    omega
  | succ m ih =>
    rw [coste]
    obtain ⟨a,w⟩ := exacta.mp g
    by_cases f : Alguna x D U
    · rw [ite_eq_left ((verifica u).mpr f)]
      omega
    rw [ite_eq_right (mt (verifica u).mp f),suma]
    obtain ⟨i,j,k,v,p,q,r⟩ := w.resolve_left f
    have := positivo p
    have := positivo q
    have := positivo r
    have a₀ := ih (by omega) p (by omega)
    have a₁ := ih (by omega) q (by omega)
    have a₂ := ih (by omega) r (by omega)
    rw [ite_eq_right (by omega)]
    omega

theorem finito (u : 0<U) : Cubre x D U n ↔
    0<coste ((n-1)/2) x D U ∧ coste ((n-1)/2) x D U≤n := by
  exact ⟨fun h=>completo u h (by omega),fun h=>mas (correcto u h.1).1 h.2⟩

end CodexBAvocetasUnArbolFinitoParaUnNumeroDadoDeReglas
#print axioms CodexBAvocetasUnArbolFinitoParaUnNumeroDadoDeReglas.mas
#print axioms CodexBAvocetasUnArbolFinitoParaUnNumeroDadoDeReglas.correcto
#print axioms CodexBAvocetasUnArbolFinitoParaUnNumeroDadoDeReglas.completo
#print axioms CodexBAvocetasUnArbolFinitoParaUnNumeroDadoDeReglas.finito
