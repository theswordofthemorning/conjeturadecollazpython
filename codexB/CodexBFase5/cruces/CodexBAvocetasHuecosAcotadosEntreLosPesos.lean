import CodexBAvocetasJuntarLosRestosDeLaBanda

/- Codex B · R840 · Avocetas. Si las filas son invariantes y la última distingue dos clases, las dos paridades de las columnas ternarias tienen huecos acotados en el peso. La banda sirve a cualquier altura. -/
namespace CodexBAvocetasHuecosAcotadosEntreLosPesos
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

open CodexBAvocetasNingunPeriodoConTritosLibres (uniforme)
open CodexBAvocetasJuntarLosRestosDeLaBanda (junta_todas)
open CodexBAvocetasLibertad (cambia salto invariantes distinto)

def CadaBanda (n m B : ℕ) (G : Tabla) (b : Bool) :=
  ∀ W>0, ∃ w, W≤w ∧ w≤W+B ∧ ∃ y, y%3≠0 ∧ y<3^w ∧ lee n G (3^w*m) y=b

theorem no_banda (u : Invariantes G) (a : Distingue (G n)) (p : 0<m) :
    ∃ B, ∀ W>0, ¬Banda n m W B G := by
  obtain ⟨s,t,r,_,f⟩ := finita p n
  obtain ⟨H,h⟩ := uniforme (u n) a t r
  obtain ⟨k,l,B,g⟩ := f H
  exact ⟨B,fun W z b=>h k l W (junta_todas g z u b)⟩

theorem una (u : Invariantes G) (a : Distingue (G n)) (p : 0<m) (b : Bool) :
    ∃ B, CadaBanda n m B G b := by
  obtain ⟨B,g⟩ := no_banda (invariantes u (!b)) (distinto a (!b)) p
  refine ⟨B,fun W v=>?_⟩
  have e := g W v
  unfold Banda at e
  push Not at e
  obtain ⟨w,t,h,y,c,d,f⟩ := e
  refine ⟨w,t,h,y,c,d,?_⟩
  rw [CodexBAvocetasLibertad.salto] at f
  cases b <;> cases j : lee n G (3^w*m) y <;> simp [j] at f ⊢

theorem ambas (u : Invariantes G) (a : Distingue (G n)) (p : 0<m) :
    ∃ B, ∀ b, CadaBanda n m B G b := by
  obtain ⟨C,x⟩ := una u a p false
  obtain ⟨D,y⟩ := una u a p true
  refine ⟨max C D,fun b W v=>?_⟩
  cases b
  · obtain ⟨w,l,k,h⟩ := x W v
    exact ⟨w,l,by omega,h⟩
  obtain ⟨w,l,k,h⟩ := y W v
  exact ⟨w,l,by omega,h⟩

end CodexBAvocetasHuecosAcotadosEntreLosPesos
#print axioms CodexBAvocetasHuecosAcotadosEntreLosPesos.no_banda
#print axioms CodexBAvocetasHuecosAcotadosEntreLosPesos.una
#print axioms CodexBAvocetasHuecosAcotadosEntreLosPesos.ambas
