import CodexBAvocetasElAmarreToleraHuecosExponenciales

/- Codex B · R857 · Avocetas. El ancho en pesos se puede fijar antes de conocer la tabla y las dos clases. La altura inicial sí puede depender de ellas. -/
namespace CodexBAvocetasAnchoIndependienteDeLasClases
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasColumnas (Respeta Invariantes Distingue)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasEliminacion (Tabla lee)
open CodexBAvocetasCuatroPorImpar (ceros)
open CodexBLasCuatroEscalasDelPuente (variable_grande)
open CodexBLosDosExtremosDeLaDireccion (resto coinciden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasUnSaltoQueVuelveAlIntervalo
variable {r k w b c Z N M P i j : ℕ} {f : Fila}

open CodexBAvocetasElMargenDelSalto
open CodexBAvocetasUnTritoMenosDePeriodo (Periodica quita)
variable {W H A B d h : ℕ}

open CodexBAvocetasSoloSeUsanFinitasEscalas (Hasta finita)
open CodexBAvocetasUnaBandaDePesosDaLasEscalas (Banda en mixta)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana)
variable {n m : ℕ} {G : Tabla}

open CodexBAvocetasNingunPeriodoConTritosLibres (fija)
open CodexBAvocetasJuntarLosRestosDeLaBanda (junta_todas)
open CodexBAvocetasLibertad (cambia salto invariantes distinto)

open CodexBAvocetasReducirTodoElPeriodo (reduce)

def Frecuencia (n m B : ℕ) :=
  ∀ G, Invariantes G → Distingue (G n) →
    ∃ A, ∀ W≥A, ∀ b, ∃ w, W≤w ∧ w≤W+B ∧
      ∃ y, y%3≠0 ∧ y<3^w ∧ lee n G (3^w*m) y=b

theorem con_fijos (t : 0<M) (r : ℕ) :
    ∃ H, ∀ k≥H, ∀ f, Respeta f → Distingue f →
      ∃ A, ∀ W≥A, ¬Periodica f r (3^W*2^k) (3^W*M) := by
  obtain ⟨h,P,o,e⟩ := Nat.exists_eq_two_pow_mul_odd t.ne'
  have p : 0<P := by by_contra! b;rw [show P=0 by omega,mul_zero] at e;omega
  obtain ⟨k,w,g⟩ := existe r
  refine ⟨h+(k+2)+P,fun H m f u l=>?_⟩
  obtain ⟨L,a⟩ := fija u l p r
  refine ⟨L+3,fun W b z=>?_⟩
  rw [e] at z
  apply a _ _ (reduce u g p (Nat.coprime_two_left.mpr o) m z)
  have v : 2^(L+3)≤3^W := (Nat.pow_le_pow_right (by decide : 0<2) b).trans
    (Nat.pow_le_pow_left (by decide) _)
  rw [pow_add] at v
  exact (show 6*2^L≤3^W by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem excluye (p : 0<m) (n : ℕ) :
    ∃ B, ∀ G, Invariantes G → Distingue (G n) → ∃ A, ∀ W≥A, ¬Banda n m W B G := by
  obtain ⟨s,t,r,_,f⟩ := finita p n
  obtain ⟨H,h⟩ := con_fijos t r
  obtain ⟨k,l,B,g⟩ := f H
  refine ⟨B,fun G u a=>?_⟩
  obtain ⟨A,v⟩ := h k l _ (u n) a
  exact ⟨A+1,fun W z b=>v W (by omega) (junta_todas g (by omega) u b)⟩

theorem depende (p : 0<m) (n : ℕ) : ∃ B, Frecuencia n m B := by
  obtain ⟨B,g⟩ := excluye p n
  refine ⟨B,fun G u a=>?_⟩
  have e (b : Bool) := g _ (invariantes u (!b)) (distinto a (!b))
  choose A t using e
  refine ⟨max (A true) (A false),fun W l b=>?_⟩
  have d := t b W (by cases b <;> omega)
  unfold Banda at d
  push Not at d
  obtain ⟨w,v,h,y,c,r,f⟩ := d
  refine ⟨w,v,h,y,c,r,?_⟩
  rw [CodexBAvocetasLibertad.salto] at f
  cases b <;> cases j : lee n G (3^w*m) y <;> simp [j] at f ⊢

end CodexBAvocetasAnchoIndependienteDeLasClases
#print axioms CodexBAvocetasAnchoIndependienteDeLasClases.con_fijos
#print axioms CodexBAvocetasAnchoIndependienteDeLasClases.excluye
#print axioms CodexBAvocetasAnchoIndependienteDeLasClases.depende
