import CodexBDocePuentes

/- Codex B · R207. Cada valle tiene a lo sumo una salida.
   Carecer de salida equivale a subir para siempre mediante
   las dos reglas puras. Se mantienen las dos alternativas. -/
namespace CodexBUnaCimaPorValle
open CodexBAntesDeDosImpares (sigue valor)
open CodexBVallesYAltos (Sube Valle Alto anterior revierte minimo cumbre)
open CodexBInicioDeUnaSubida (Entra)
open CodexBCancelaLaSubida (normal cancela fija positivo subiendo)
open CodexBDocePuentes (Puente Ruta)
open CodexBCuatroFormulasParaTodos (donde exacta)
open CodexBDosSustituciones (Regla)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {r s t a b k m n : ℕ}
set_option maxHeartbeats 1900000

def Racha (x n : ℕ) := ∀ i<n, Sube (sigue^[i] x)
def SinFin (x : ℕ) := ∀ i, Regla (sigue^[i] x) (sigue^[i+1] x)

theorem tramo (p : 0<r) (g : Racha r n) :
    0<sigue^[n] r ∧ normal (sigue^[n] r)=normal r ∧ (0<n → Entra (sigue^[n] r)) := by
  induction n with
  | zero => exact ⟨p,rfl,by intro e;omega⟩
  | succ n ih =>
    obtain ⟨q,e,_⟩ := ih (fun i t=>g i (by omega))
    have t := g n (by omega)
    rw [Function.iterate_succ_apply']
    exact ⟨q.trans ((donde q).mpr t),(subiendo q t).symm.trans e,fun _=>(revierte q t).1⟩

theorem sube_hasta (p : 0<r) (g : Entra r ∨ Sube r) :
    ∃ n, Racha (normal r) n ∧ sigue^[n] (normal r)=r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : Entra r
    · obtain ⟨q,l,a,v⟩ := anterior p h
      obtain ⟨n,k,e⟩ := ih _ l q (.inr a)
      rw [cancela p h]
      refine ⟨n+1,?_,by rw [Function.iterate_succ_apply',e,v]⟩
      intro i t
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ t) with u|u
      · exact k i u
      rw [u,e];exact a
    rw [fija ⟨h,g.resolve_left h⟩]
    exact ⟨0,by intro i t;omega,rfl⟩

theorem inyectiva (a : Alto s) (b : Alto t) (e : normal s=normal t) : s=t := by
  obtain ⟨m,h,f⟩ := sube_hasta (cumbre a) (.inl a.1)
  obtain ⟨n,g,j⟩ := sube_hasta (cumbre b) (.inl b.1)
  rw [e] at h f
  rcases lt_trichotomy m n with l|l|l
  · exact False.elim (a.2 (f ▸ g m l))
  · rw [l,j] at f;exact f.symm
  exact False.elim (b.2 (j ▸ h n l))

theorem funcional (f : Puente r s) (g : Puente r t) : s=t := by
  obtain ⟨a,u,v,h⟩ := f
  obtain ⟨b,i,j,k⟩ := g
  rw [←h,←k,inyectiva u i (v.trans j.symm)]

theorem salida (h : Valle r) : (∃ s, Puente r s) ↔ ∃ i, ¬Sube (sigue^[i] r) := by
  constructor
  · rintro ⟨_,k,g,v,_⟩
    obtain ⟨n,_,t⟩ := sube_hasta (cumbre g) (.inl g.1)
    exact ⟨n,by rw [←v,t];exact g.2⟩
  intro g
  have a := Nat.find_spec g
  have b : Racha r (Nat.find g) := fun i l=>Classical.byContradiction (Nat.find_min g l)
  have t : 0<Nat.find g := by
    by_contra! u
    rw [show Nat.find g=0 by omega] at a
    exact a h.2
  obtain ⟨_,k,v⟩ := tramo (minimo h) b
  exact ⟨_,_,⟨v t,a⟩,k.trans (fija h),rfl⟩

theorem infinita (p : 0<r) : SinFin r ↔ ∀ i, Sube (sigue^[i] r) := by
  constructor
  · intro g i
    have h := g i
    rcases h with ⟨_,e,_⟩|⟨_,e,_⟩ <;> unfold Sube <;> omega
  intro h i
  have q := (tramo (n:= i) p (fun j _=>h j)).1
  rw [Function.iterate_succ_apply']
  exact (exacta q).mp ((donde q).mpr (h i))

theorem atasco (h : Valle r) : SinFin r ↔ ¬∃ s, Puente r s := by
  rw [salida h,infinita (minimo h)]
  simp

theorem excepcion (h : Valle r) (e : SinFin r) : ¬Identicos (valor r) 1 := by
  intro g
  have u := (CodexBDocePuentes.resuelve r).mp g
  rw [fija h] at u
  rcases u.cases_head with z|⟨s,t,_⟩
  · exact (minimo h).ne' z
  exact (atasco h).mp e ⟨s,t⟩

end CodexBUnaCimaPorValle
#print axioms CodexBUnaCimaPorValle.tramo
#print axioms CodexBUnaCimaPorValle.sube_hasta
#print axioms CodexBUnaCimaPorValle.inyectiva
#print axioms CodexBUnaCimaPorValle.funcional
#print axioms CodexBUnaCimaPorValle.salida
#print axioms CodexBUnaCimaPorValle.atasco
#print axioms CodexBUnaCimaPorValle.excepcion
