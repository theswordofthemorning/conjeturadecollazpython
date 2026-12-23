import CodexBIntervaloHoja

/- Codex B · Elección de una hoja marcada para siempre en la propia
   clase de un supuesto contraejemplo. No se cambia de clase al
   buscar el primer representante de una fase. -/
namespace CodexBHojaFija
open Salidas Finset CodexBHojaV CodexBReglasHojas CodexBEntrada
open CodexBMedidaV CodexBFiltroHoja CodexBSumaFiltro CodexBIntervaloHoja
open CodexBIdentidad IgualdadIdentitaria CodexBSincronia
variable {x y z n i j : ℕ}

theorem claseDe (e : Coinciden x y) : Identicos x y := by
  obtain ⟨d,f⟩ := e
  exact (shortcut _ _).mpr ⟨d,d,f⟩

theorem trans (p : Coinciden x y) (q : Coinciden y z) : Coinciden x z := by
  obtain ⟨i,e⟩ := p
  obtain ⟨j,u⟩ := q
  exact ⟨max i j,(posterior e (le_max_left _ _)).trans (posterior u (le_max_right _ _))⟩

theorem sim (p : Coinciden x y) : Coinciden y x := by
  obtain ⟨i,e⟩ := p
  exact ⟨i,e.symm⟩

theorem primera (p : Hoja x) (g : ¬Identicos x 1) :
    ∃ y, Primera y ∧ y≤x ∧ Coinciden x y := by
  classical
  have h : ∃ y, Hoja y ∧ Coinciden x y := ⟨x,p,0,rfl⟩
  obtain ⟨u,e⟩ := Nat.find_spec h
  exact ⟨_,⟨u,fun r=>g (identicos_trans (claseDe e) r),fun z t f=>Nat.find_min' h
    ⟨t,trans e f⟩⟩,Nat.find_min' h ⟨p,0,rfl⟩,e⟩

theorem otra_fase (p : Minima x) (l : 0< i) :
    ∃ y, Queda y ∧ x<y ∧ y≤cadena x i ∧ Coinciden (cadena x i) y := by
  have f := misma p.1 i
  have v : ¬Identicos (cadena x i) 1 := fun q=>p.2.1 ((clase
    (identicos_trans (identicos_symm f) q)).mpr ⟨0,CodexBCancelarTotal.uno⟩)
  obtain ⟨y,g,t,e⟩ := primera (CodexBHojaV.hojas p.1 i) v
  have h := identicos_trans (identicos_symm f) (claseDe e)
  have u : x<y := by
    refine lt_of_le_of_ne (p.2.2 y g.1 h) ?_
    rintro rfl
    have r := CodexBHojaV.reloj p.1 p.2.1 (j:=0) e
    omega
  exact ⟨y,⟨g,fun a=>u.not_ge (a.2.2 _ p.1 (identicos_symm h))⟩,u,t,e⟩

theorem testigo (p : 0<x) (g : ¬Identicos x 1) :
    ∃ y, Queda y ∧ Identicos x y ∧ y≤1024*x+341 := by
  obtain ⟨a,t,l,r⟩ := CodexBDetectaHoja.descenso p
  obtain ⟨b,u,h,m⟩ := CodexBHojaV.hay t
  have k := identicos_trans r h
  obtain ⟨z,f,d,e⟩ := primera u (fun q=>g (identicos_trans k q))
  have o := identicos_trans k (claseDe e)
  by_cases w : Minima z
  · obtain ⟨y,c,_,s,q⟩ := otra_fase w (by decide : 0<1)
    have j := identicos_trans (identicos_symm (misma w.1 1)) (claseDe q)
    change y≤64*z+21 at s
    exact ⟨y,c,identicos_trans o j,by omega⟩
  exact ⟨z,⟨f,w⟩,o,by omega⟩

theorem criterio : Collatz ↔ ¬∃ y, Queda y := by
  constructor
  · rintro p ⟨y,g⟩
    exact g.1.2.1 ((llega_a_1_iff _).mp (p _ (positiva g.1.1)))
  intro q x h
  apply (llega_a_1_iff _).mpr
  by_contra e
  obtain ⟨y,g,_⟩ := testigo h e
  exact q ⟨y,g⟩

end CodexBHojaFija

#print axioms CodexBHojaFija.otra_fase
#print axioms CodexBHojaFija.testigo
#print axioms CodexBHojaFija.criterio

