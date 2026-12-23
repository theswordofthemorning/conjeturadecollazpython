import CodexBTechoHastaD

/- Codex B · R198. Sólo dos retornos a D pueden subir.
   Se puede esperar cualquier número de V entre dos D.
   Las demás vueltas contraen con la misma cota afín. -/
namespace CodexBLosRegresosAD
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee)
open CodexBOchoFilas (U)
open CodexBRetornoDeLetras (sitio)
open CodexBCuatroPasosDeUve (Activa Baja activa)
open CodexBTechoHastaD (EsD Primera Vuelve a_o_d techo baja uno dos universal)
open CodexBDosDibujosDeAscenso (marca puntos)
open CodexBSeisArranques (sube)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y i j d : ℕ}
set_option maxHeartbeats 1700000

theorem unica (a : Vuelve x i) (b : Vuelve x j) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim (b.2.2 _ a.1 l a.2.1)
  · exact l
  exact False.elim (a.2.2 _ b.1 l b.2.1)

theorem por_a (p : Sitio x) (h : EsD x) (g : lee (U x)=.A) : 4*U x=3*x+2 := by
  rcases activa p (.inr h) with ⟨e,_⟩|⟨_,t⟩
  · simp [CodexBCuatroPasosDeUve.Ocho,g] at e
  exact t

theorem dd (p : Sitio x) (h : EsD x) (g : EsD (U x)) :
    Vuelve x 1 ∧ marca x=2 ∧ 2*U x=3*x+1 := by
  refine ⟨⟨by decide,g,fun i a b=>False.elim (by omega)⟩,?_,sube p (.inr h) g⟩
  unfold EsD at h g
  simp [marca,puntos,h,g]

theorem dad (p : Sitio x) (h : EsD x) (e : lee (U x)=.A) (g : EsD (U (U x))) :
    Vuelve x 2 ∧ marca x=1 ∧ 8*U (U x)=9*x+10 := by
  have k := sube (sitio p) (.inl e) g
  have t := por_a p h e
  refine ⟨⟨by decide,g,fun i a b=>?_⟩,?_,by omega⟩
  · rw [show i=1 by omega];unfold EsD;change lee (U x)≠_;simp [e]
  unfold EsD at h g
  simp [marca,puntos,h,e,g]

theorem otras (p : Sitio x) (h : EsD x) (g : Vuelve x d)
    (a : ¬EsD (U x)) (e : lee (U x)=.A → ¬EsD (U (U x))) :
    32*U^[d] x≤27*x+58 := by
  have t := uno p g
  have r := CodexBCuatroPasosDeUve.maximo p
  by_cases k : lee (U x)=.A
  · have m := por_a p h k
    have v := dos p g a
    rcases activa (sitio p) (.inl k) with ⟨u,z⟩|⟨_,z⟩
    · have j := u.resolve_left (e k)
      rw [show techo (U (U x))=3*U (U x)+4 by simp [techo,j]] at v
      omega
    have f := universal (U (U x))
    omega
  unfold EsD at a
  rw [techo,ite_eq_right a,ite_eq_right k] at t
  omega

theorem clasifica (p : Sitio x) (h : EsD x) (g : Vuelve x d) :
    (d=1 ∧ marca x=2 ∧ 2*U^[d] x=3*x+1) ∨
    (d=2 ∧ marca x=1 ∧ 8*U^[d] x=9*x+10) ∨
    (marca x=0 ∧ 32*U^[d] x≤27*x+58) := by
  by_cases a : EsD (U x)
  · obtain ⟨c,u,v⟩ := dd p h a
    rw [unica g c]
    exact .inl ⟨rfl,u,v⟩
  by_cases r : lee (U x)=.A ∧ EsD (U (U x))
  · obtain ⟨c,u,v⟩ := dad p h r.1 r.2
    rw [unica g c]
    exact .inr (.inl ⟨rfl,u,v⟩)
  refine .inr (.inr ⟨?_,otras p h g a (fun e f=>r ⟨e,f⟩)⟩)
  unfold EsD at h a r
  simp [marca,puntos,h,a,r]

theorem decide_subida (p : Sitio x) (h : EsD x) (g : Vuelve x d) :
    (x<U^[d] x ↔ 0<marca x) ∧ (U^[d] x<x ↔ marca x=0) := by
  have := (a_o_d p h).1
  rcases clasifica p h g with ⟨_,u,v⟩|⟨_,u,v⟩|⟨u,v⟩ <;> omega

end CodexBLosRegresosAD
#print axioms CodexBLosRegresosAD.dd
#print axioms CodexBLosRegresosAD.dad
#print axioms CodexBLosRegresosAD.otras
#print axioms CodexBLosRegresosAD.clasifica
#print axioms CodexBLosRegresosAD.decide_subida
