import CodexBAvocetasUnaBandaDePesosDaLasEscalas

/- Codex B · R839 · Avocetas. El mismo período en las filas de cada resto unidad da un período multiplicado por la potencia de tres sobre toda la ventana. -/
namespace CodexBAvocetasJuntarLosRestosDeLaBanda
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

open CodexBDosPeriodosEnElMismoIntervalo (Periodo junta)

def Fuerza (n m B r H P : ℕ) :=
  ∀ F, Hasta n m B F → ∀ i, Ventana r H i → Ventana r H (i+P) →
  F n (i+P)=F n i

theorem separa (g : Dentro r (3^W*2^H) i) : Ventana r H (i/3^W) := by
  have a : 0<3^W := by positivity
  have l := g.1
  have u := g.2
  rw [mul_assoc,mul_comm (3^W)] at l u
  exact ⟨(Nat.le_div_iff_mul_le a).mpr l,(Nat.div_lt_iff_lt_mul a).mpr u⟩

theorem agrupa (e : i ≡ j [MOD 3^W*P]) :
    i%3^W=j%3^W ∧ i/3^W ≡ j/3^W [MOD P] := by
  have a : i%3^W=j%3^W := e.of_dvd (dvd_mul_right _ _)
  refine ⟨a,Nat.ModEq.mul_left_cancel' (by positivity : 3^W≠0) ?_⟩
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (i%3^W))
  rw [Nat.div_add_mod,a,Nat.div_add_mod]
  exact e

theorem junta_todas (g : Fuerza n m B r H P) (p : 0<W) (u : Invariantes G)
    (l : Banda n m W B G) : Periodica (G n) r (3^W*2^H) (3^W*P) := by
  intro i j a b t _ e
  obtain ⟨s,z⟩ := agrupa e
  have y : (i%3^W)%3≠0 := by
    rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self _ p.ne')]
  have k := g _ (mixta u l p y (Nat.mod_lt _ (by positivity)))
  have o : Periodo (fun x=>en W (i%3^W) G n x=true) (2^H*r) (2^H*(r+1)) P := by
    intro x f h
    exact Bool.eq_iff_iff.mp (k x ⟨f,by omega⟩ ⟨by omega,h⟩).symm
  obtain ⟨f,h⟩ := separa a
  obtain ⟨c,d⟩ := separa b
  have v := Bool.eq_iff_iff.mpr (junta o f h c d z)
  unfold en at v
  rwa [Nat.div_add_mod,s,Nat.div_add_mod] at v

end CodexBAvocetasJuntarLosRestosDeLaBanda
#print axioms CodexBAvocetasJuntarLosRestosDeLaBanda.separa
#print axioms CodexBAvocetasJuntarLosRestosDeLaBanda.agrupa
#print axioms CodexBAvocetasJuntarLosRestosDeLaBanda.junta_todas
