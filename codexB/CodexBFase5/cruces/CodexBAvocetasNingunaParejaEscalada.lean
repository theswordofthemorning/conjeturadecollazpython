import CodexBAvocetasDesdeSetecientosCuatro

/- Codex B · R712 · Avocetas. Un bloque entero elude todos los exponentes y ambos relojes hasta d más cinco. A partir de 704 hay una cota de longitud y desde 1504 se mejora. -/
namespace CodexBAvocetasNingunaParejaEscalada
open Finset
open CodexBAvocetasDesdeSetecientosCuatro
open CodexBAvocetasRelojesCompletos (aciertos)
open CodexBAvocetasLibreEnEscalaFinita (Alguna basta)
open CodexBAvocetasFilaDeUves (N Libre)
open CodexBAvocetasHuecoExponencial (vacio)
open CodexBAvocetasCertificado (toca lectura)
open scoped Classical

def prueba (d i : ℕ) := (List.range (d+7)).any fun k=>
  toca (d+5) (N d i (2*3^k)) (N d i (3*3^k))

def Hueco (d m : ℕ) := ∃ b, 0<b ∧ 2^m*(b+1)≤2^d ∧
  ∀ i<2^m, ∀ k, ¬Libre d (2^m*b+i) k

variable {d i m : ℕ}

theorem decision (l : i<2^d) : prueba d i=true ↔ Alguna d i := by
  rw [basta l]
  simp only [prueba,List.any_eq_true,List.mem_range,lectura,Libre]

theorem hueco (l : m≤d) (t : (aciertos d).card+1<2^(d-m)) : Hueco d m := by
  obtain ⟨b,p,v,g⟩ := vacio (aciertos d) (m:=2^m) (by positivity) t
  have a := Nat.mul_le_mul_left (2^m) (show b+1≤2^(d-m) from v)
  rw [←pow_add,Nat.add_sub_of_le l] at a
  refine ⟨b,p,a,fun i u k f=>?_⟩
  rw [Nat.mul_succ] at a
  apply g i u
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),k,f⟩

theorem inicial (t : 704≤d) : Hueco d (d/64) :=
  hueco (Nat.div_le_self ..) (sesenta_y_cuatro t)

theorem mejora (t : 1504≤d) : Hueco d (d/32) :=
  hueco (Nat.div_le_self ..) (treinta_y_dos t)

end CodexBAvocetasNingunaParejaEscalada
#print axioms CodexBAvocetasNingunaParejaEscalada.decision
#print axioms CodexBAvocetasNingunaParejaEscalada.hueco
#print axioms CodexBAvocetasNingunaParejaEscalada.inicial
#print axioms CodexBAvocetasNingunaParejaEscalada.mejora
