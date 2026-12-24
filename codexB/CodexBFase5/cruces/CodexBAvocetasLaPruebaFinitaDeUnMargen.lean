import CodexBAvocetasUnaAlturaDeSemillas

/- Codex B · R1026 · Avocetas. Para copiar todas las firmas de peso al menos W en rachas de una longitud fijada, el margen elegido se decide comprobando sólo el peso W y un intervalo finito de alturas. -/
namespace CodexBAvocetasLaPruebaFinitaDeUnMargen
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasLosDosExtremosDeUnaFirma (par non)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
variable {H W L M C : ℕ}
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas existen)

def Copia (L W C : ℕ) :=
  ∀ d i w y, Firma d i w y → W≤w → Racha (d+C) w y L

def Pendientes (L W H C : ℕ) :=
  ∀ d, d+C<H → ∀ i y, Firma d i W y → Racha (d+C) W y L

theorem propaga (g : ∀ d i y, Firma d i W y → Racha (d+C) W y L) :
    Copia L W C := by
  intro d
  induction d with
  | zero =>
    intro i w y h p
    have a := ancho h
    rw [show w=W by omega] at h ⊢
    exact g _ _ _ h
  | succ d ih =>
    intro i w y h p
    rcases Nat.eq_or_lt_of_le p with rfl|v
    · exact g _ _ _ h
    obtain ⟨j,u,x,b,f,l,r,t,_⟩ := baja h
    rw [r,show d+1+C=d+C+1 by omega]
    exact anade (ih j u x f (by omega)) l

theorem minimo (v : 1≤W) (s : Semillas L W H) :
    Copia L W C ↔ Pendientes L W H C := by
  constructor
  · exact fun g d _ i y f=>g d i W y f le_rfl
  intro h
  apply propaga
  intro d i y f
  by_cases t : d+C<H
  · exact h d t i y f
  exact todas v s (by omega : H≤d+C) y (unidad f v) (limite f)

theorem techo (v : 1≤W) (s : Semillas L W H) (b : H≤W+C) :
    Copia L W C := by
  apply (minimo v s).mpr
  intro d e i y f
  have := ancho f
  omega

theorem universal (L : ℕ) : ∃ W≥2, ∃ H, Copia L W (H-W) ∧
    ∀ C, Copia L W C ↔ Pendientes L W H C := by
  obtain ⟨W,v,H,s,_⟩ := existen L
  exact ⟨W,v,H,techo (by omega) s (by omega),fun _=>minimo (by omega) s⟩

end CodexBAvocetasLaPruebaFinitaDeUnMargen
#print axioms CodexBAvocetasLaPruebaFinitaDeUnMargen.propaga
#print axioms CodexBAvocetasLaPruebaFinitaDeUnMargen.minimo
#print axioms CodexBAvocetasLaPruebaFinitaDeUnMargen.techo
#print axioms CodexBAvocetasLaPruebaFinitaDeUnMargen.universal
