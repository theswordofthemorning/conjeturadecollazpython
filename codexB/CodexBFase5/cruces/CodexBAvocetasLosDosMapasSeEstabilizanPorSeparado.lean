import CodexBAvocetasSieteIdentidadesEnUnSoloOrigen

/- Codex B · R2125 · Avocetas. Trasladar siempre por el paso de un
rectángulo deja fijas al fin las dos respuestas en todo el rectángulo.
La prueba no presupone que ambas respuestas sean iguales. -/
namespace CodexBAvocetasLosDosMapasSeEstabilizanPorSeparado
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Todos divide positivo)

def Pareja (x y J U : ℕ) :=
  (Todos y J U ↔ Todos x J U) ∧ (Unica y J U ↔ Unica x J U)

variable {x J U F V M : ℕ}

theorem fisica (a : Todos x J U) (d : modulo J U ∣ M) :
    Todos (x+M) J U := by
  obtain ⟨u,rfl⟩ := d
  intro q
  rw [add_assoc,←mul_add]
  exact a _

theorem eventual (P : ℕ → Prop) (h : ∀n s,P n → P (n+s)) :
    ∃b,∀n≥b,∀s,P (n+s) ↔ P n := by
  by_cases t : ∃b,P b
  · obtain ⟨b,p⟩ := t
    refine ⟨b,fun n a s=>⟨fun _=>?_,h _ _⟩⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le a
    exact h _ _ p
  push Not at t
  exact ⟨0,fun n _ s=>iff_of_false (t _) (t _)⟩

theorem fija (x : ℕ) (d : modulo J U ∣ M) :
    ∃b,∀n≥b,∀s,Pareja (x+M*n) (x+M*n+M*s) J U := by
  obtain ⟨a,f⟩ := eventual (fun n=>Todos (x+M*n) J U) (by
    intro n s h
    rw [mul_add,←add_assoc]
    exact fisica h (dvd_mul_of_dvd_left d _))
  obtain ⟨b,g⟩ := eventual (fun n=>Unica (x+M*n) J U) (by
    intro n s h
    rw [mul_add,←add_assoc]
    exact positivo h le_rfl le_rfl (dvd_mul_of_dvd_left d _))
  refine ⟨max a b,fun n l s=>?_⟩
  rw [add_assoc,←mul_add]
  exact ⟨f n ((le_max_left ..).trans l) s,g n ((le_max_right ..).trans l) s⟩

open Finset in
theorem caja (x F V : ℕ) :
    ∃b,∀s J U,J≤F → U≤V →
    Pareja (x+modulo F V*b) (x+modulo F V*b+modulo F V*s) J U := by
  classical
  have h (p : ℕ × ℕ) : ∃b,∀n≥b,∀s,p.1≤F → p.2≤V →
      Pareja (x+modulo F V*n) (x+modulo F V*n+modulo F V*s) p.1 p.2 := by
    by_cases t : p.1≤F ∧ p.2≤V
    · obtain ⟨b,g⟩ := fija x (divide t.1 t.2)
      exact ⟨b,fun n a s _ _=>g n a s⟩
    exact ⟨0,fun _ _ _ a b=>(t ⟨a,b⟩).elim⟩
  choose u v using h
  let R := (range (F+1)) ×ˢ (range (V+1))
  refine ⟨R.sup u,fun s J U a t=>v (J,U) _ (le_sup (f:=u) ?_) s a t⟩
  exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩

end CodexBAvocetasLosDosMapasSeEstabilizanPorSeparado
#print axioms CodexBAvocetasLosDosMapasSeEstabilizanPorSeparado.fisica
#print axioms CodexBAvocetasLosDosMapasSeEstabilizanPorSeparado.eventual
#print axioms CodexBAvocetasLosDosMapasSeEstabilizanPorSeparado.fija
#print axioms CodexBAvocetasLosDosMapasSeEstabilizanPorSeparado.caja
