import CodexBSeisArranques

/- Codex B · R197. Un techo para el primer regreso a D.
   Está en octavos. Es exacto en D y no crece desde otra letra. -/
namespace CodexBTechoHastaD
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (Letra lee tipo inicio fin)
open CodexBOchoFilas (U origen avanza concreta)
open CodexBRetornoDeLetras (sitio)
open CodexBCuatroPasosDeUve (Activa Baja activa local_ Ocho Dos)
open CodexBDosDibujosDeAscenso (marca puntos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z t i j n d : ℕ}
set_option maxHeartbeats 1800000

def EsD (x : ℕ) := lee x=.D
def techo (x : ℕ) := if lee x=.D then 8*x else if lee x=.A then 12*x+4 else 3*x+4

theorem universal (x : ℕ) : techo x≤12*x+4 := by unfold techo;split_ifs <;> omega

theorem a_o_d (p : Sitio x) (a : EsD x) : 17≤x ∧ x%9=8 ∧ x%4≠0 := by
  have t := CodexBCincoLetras.de_sitio p
  unfold EsD at a
  rw [a] at t
  change 8=x%9 at t
  rw [lee,ite_eq_right (by omega)] at a
  split at a
  · omega
  contradiction

theorem ocho (p : Sitio x) (h : Ocho x) : techo x≤8*x := by
  have a := CodexBInduccionEnCincoLetras.positivo p
  rcases h with u|u <;> simp [techo,u]
  omega

theorem baja (h : Baja x) : techo x=3*x+4 := by
  rcases h with u|u <;> simp [techo,u]

theorem techo_baja (p : Sitio x) (h : Baja x) : techo (U x)≤3*x+4 := by
  obtain ⟨f,k,rfl⟩ := (show ∃ f n, x = inicio f n from ⟨_,_,origen p⟩)
  unfold Baja at h
  rw [(concreta f k).2.1] at h
  rw [(avanza f k).1]
  have r : ∀ a, tipo a=8 → a=.D ∨ a=.E := by decide +kernel
  have t := CodexBOchoFilas.modulos f k
  have a : tipo (lee (fin f k))=(CodexBCincoLetras.tabla f).fin :=
    (CodexBCincoLetras.de_sitio t.2).trans t.1
  cases f <;> simp only [CodexBCincoLetras.tabla,reduceCtorEq,false_or,or_false] at h
  · exact (ocho t.2 (r _ a)).trans (by simp [inicio,fin,CodexBCincoLetras.tabla];omega)
  · exact (universal _).trans (by simp [inicio,fin,CodexBCincoLetras.tabla];omega)
  exact (universal _).trans (by simp [inicio,fin,CodexBCincoLetras.tabla];omega)

theorem sin_d (p : Sitio x) (h : ¬EsD x) : techo (U x)≤techo x := by
  unfold EsD at h
  rcases local_ p with ⟨r,t,u⟩|⟨r,_,u⟩|⟨r,_⟩|⟨r,u⟩
  · have k := ocho (sitio p) t
    have v := r.resolve_right h
    rw [show techo x=12*x+4 by simp [techo,v]];omega
  · have k := universal (U x)
    have v := r.resolve_right h
    rw [show techo x=12*x+4 by simp [techo,v]];omega
  · rw [baja r];exact techo_baja p r
  have k := universal (U x)
  rw [show techo x=3*x+4 by simp [techo,r]];omega

def Primera (x d : ℕ) := EsD (U^[d] x) ∧ ∀ i<d, ¬EsD (U^[i] x)
def Vuelve (x d : ℕ) := 0<d ∧ EsD (U^[d] x) ∧ ∀ i, 0 < i → i<d → ¬EsD (U^[i] x)

theorem alcance (p : Sitio x) (g : Primera x d) : 8*U^[d] x≤techo x := by
  induction d generalizing x with
  | zero =>
    have e : lee x=.D := g.1
    simp [techo,e]
  | succ n ih =>
    have k : Primera (U x) n := by
      rw [Primera,Function.iterate_succ_apply] at *
      exact ⟨g.1,fun i a=>g.2 (i+1) (by omega)⟩
    rw [Function.iterate_succ_apply]
    exact (ih (sitio p) k).trans (sin_d p (g.2 0 (by omega)))

theorem uno (p : Sitio x) (g : Vuelve x d) : 8*U^[d] x≤techo (U x) := by
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl _ g.1)
  | succ d =>
    rw [Function.iterate_succ_apply]
    exact alcance (sitio p) ⟨g.2.1,fun i a=>g.2.2 (i+1) (by omega) (by omega)⟩

theorem dos (p : Sitio x) (g : Vuelve x d) (h : ¬EsD (U x)) :
    8*U^[d] x≤techo (U (U x)) := by
  have t : 2≤d := by
    have := g.1
    by_contra! v
    rw [show d=1 by omega] at g
    exact h g.2.1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [add_comm,Function.iterate_add_apply]
  exact alcance (sitio (sitio p)) ⟨by rw [←Function.iterate_add_apply,add_comm];exact g.2.1,
    fun i a=>by rw [←Function.iterate_add_apply];exact g.2.2 _ (by omega) (by omega)⟩

end CodexBTechoHastaD
#print axioms CodexBTechoHastaD.techo_baja
#print axioms CodexBTechoHastaD.sin_d
#print axioms CodexBTechoHastaD.alcance
#print axioms CodexBTechoHastaD.uno
#print axioms CodexBTechoHastaD.dos
