import CodexBHojaFija

/- Codex B · Una hoja que todavía viaja obliga a una marca en
   su propia clase y en el mismo plazo. Se admiten siete pasos.
   La cota no usa reservas ni supremos. -/
namespace CodexBSiete
open Salidas Finset CodexBHojaV CodexBReglasHojas CodexBEntrada
open CodexBMedidaV CodexBFiltroHoja CodexBSumaFiltro CodexBIntervaloHoja
open CodexBIdentidad IgualdadIdentitaria CodexBPrimerasHojas
variable {x y z n i j d : ℕ}

theorem retraso (p : Sola d x) (h : 0< i) (l : 6*i<d) :
    ∃ y, Marca d y ∧ x<y ∧ y≤cadena x i ∧ iterar d y=iterar (d-6*i) x := by
  have e := CodexBCopiasReloj.final p.1 l
  have v := CodexBReglasHojas.atras p.2.1 (Nat.sub_le d (6*i))
  obtain ⟨y,g,t,r⟩ := destino (CodexBHojaV.hojas p.1 i) (e.symm ▸ v : 2< iterar d (cadena x i))
  have u := r.symm.trans e
  have m : x<y := by
    by_contra! f
    have := (p.2.2 y f g.1 _ (Nat.sub_le d (6*i)) d le_rfl u.symm).2
    omega
  refine ⟨y,⟨g,?_⟩,m,t,u⟩
  intro f
  exact m.ne ((f.2.2 x m.le p.1 d le_rfl _ (Nat.sub_le d (6*i)) u).1.symm)

theorem eco (p : Temprana d x) (l : 7≤d) :
    ∃ y, Marca d y ∧ x≤y ∧ y≤64*x+21 ∧ Identicos x y := by
  by_cases a : Sola d x
  · obtain ⟨y,g,k,t,e⟩ := retraso a (by decide : 0<1) (by omega)
    exact ⟨y,g,k.le,t,(shortcut _ _).mpr ⟨_,_,e.symm⟩⟩
  exact ⟨x,⟨p,a⟩,le_rfl,by omega,identicos_refl _⟩

theorem activa (p : Hoja x) (g : 2< iterar d x) (l : 7≤d) :
    ∃ y, Marca d y ∧ y≤64*x+21 ∧ Identicos x y := by
  obtain ⟨z,q,a,r⟩ := destino p g
  obtain ⟨y,h,_,t,e⟩ := eco q l
  exact ⟨y,h,by omega,identicos_trans ((shortcut _ _).mpr ⟨d,d,r⟩) e⟩

theorem cada_plazo (p : 0<x) (g : ¬Identicos x 1) (l : 7≤d) :
    ∃ y, Marca d y ∧ y≤1024*x+341 ∧ Identicos x y := by
  obtain ⟨a,t,r,k⟩ := CodexBDetectaHoja.descenso p
  obtain ⟨b,u,h,v⟩ := CodexBHojaV.hay t
  have q := identicos_trans k h
  have f := (fuera (positiva u)).mp (fun e=>g (identicos_trans q e)) d
  obtain ⟨y,m,b,j⟩ := activa u f l
  exact ⟨y,m,by omega,identicos_trans q j⟩

theorem despeje (n : ℕ) (l : 7≤d) (h : ∀ y≤1024*n+341, ¬Marca d y) :
    ∀ x, 0<x → x≤n → Identicos x 1 := by
  intro x p t
  by_contra g
  obtain ⟨y,m,v,_⟩ := cada_plazo p g l
  exact h y (by omega) m

theorem criterio : Collatz ↔ ∀ n, ∃ d, 7≤d ∧ ∀ y≤n, ¬Marca d y := by
  constructor
  · intro p n
    have h (y : ℕ) : ∃ a, ∀ d≥a, ¬Marca d y := by
      obtain ⟨a,f⟩ := fijo y
      exact ⟨a,fun d l t=>CodexBHojaFija.criterio.mp p ⟨y,(f d l).mp t⟩⟩
    choose a g using h
    let r := (range (n+1)).sup a
    refine ⟨max 7 r,le_max_left _ _,fun y t=>g y _ ?_⟩
    exact le_max_of_le_right (le_sup (s:=range (n+1)) (f:=a) (mem_range.mpr (by omega)))
  intro v x p
  obtain ⟨d,l,q⟩ := v (1024*x+341)
  exact (llega_a_1_iff _).mpr (despeje x l q x p le_rfl)

end CodexBSiete

#print axioms CodexBSiete.retraso
#print axioms CodexBSiete.cada_plazo
#print axioms CodexBSiete.despeje
#print axioms CodexBSiete.criterio

