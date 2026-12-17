/- Los precios finitos superiores al propio origen recorren exactamente
   los terminales que se encuentran en T con un positivo menor. -/
import PrecioMinimo
namespace CoberturaPrecio
open Salidas TechoTerminal MinimosTecho SaltoMinimo PrecioMinimo
open TerminalesHuella VecinasPrefijo PersistenciaTecho
variable {M x y a b j : Nat}

theorem aislado (p : Terminal x) (r : Red x a b) : a=x ↔ b=x := by
  induction r with
  | base => exact Iff.rfl
  | @baja a b g u t =>
    have h := (menor g t).2.1
    exact ⟨fun e => False.elim (p _ (e ▸ t)),fun _ => by omega⟩
  | vuelta _ ih => exact ih.symm
  | unir _ _ ih ij => exact ih.trans ij

theorem hallar (p : Minimo M x) (r : Red a x y) (v : y<x) :
    ∃ H, M<H ∧ H≤a ∧ Primero H x := by
  obtain ⟨H,t,u⟩ := OctavaDoble.primero (P:=fun L => ∃ z, Red L x z ∧ z<x)
    (n:=a) ⟨y,r,v⟩
  obtain ⟨z,w,d⟩ := t
  refine ⟨H,?_,Nat.le_of_not_lt fun e => u _ e ⟨y,r,v⟩,⟨z,w,d⟩,
    fun l b q k => Nat.le_of_not_lt fun e => u _ e ⟨b,q,k⟩⟩
  exact Nat.lt_of_not_ge (fun e => Nat.not_le.mpr d (p.2.2 z (ampliar e w)))

theorem tramo (g : 0<x) (j : Nat) : ∃ L, Red L x (iterar j x) := by
  induction j with
  | zero => exact ⟨x,.base g (Nat.le_refl _)⟩
  | succ j ih =>
    obtain ⟨L,r⟩ := ih
    have h := limites r
    rw [sumar j 1]
    exact ⟨L+T (iterar j x),.unir (ampliar (by omega) r) (pasoT h.2.2.1 (by omega) (by omega))⟩

theorem libre (g : 0<x) (d : 0<y) : (∃ L, Red L x y) ↔ Copa.Junta x y := by
  constructor
  · rintro ⟨_,r⟩
    exact reunion r
  rintro ⟨i,j,t⟩
  obtain ⟨a,p⟩ := tramo g i
  obtain ⟨b,q⟩ := tramo d j
  rw [t] at p
  exact ⟨a+b,.unir (ampliar (by omega) p) (.vuelta (ampliar (by omega) q))⟩

theorem cubre (g : 1<x) :
    (∃ H, x<H ∧ Primero H x) ↔ Terminal x ∧ ∃ y, 0<y ∧ y<x ∧ Copa.Junta x y := by
  constructor
  · rintro ⟨H,b,⟨y,r,d⟩,q⟩
    refine ⟨?_,y,(limites r).2.2.1,d,reunion r⟩
    intro a t
    exact Nat.not_le.mpr b (q x a (.baja (by omega) (Nat.le_refl _) t) (menor (by omega) t).2.1)
  rintro ⟨t,y,h,b,u⟩
  have p : Minimo x x := ⟨g,Nat.le_refl _,fun z r => Nat.le_of_eq ((aislado t r).mp rfl).symm⟩
  obtain ⟨L,r⟩ := (libre (by omega) h).mpr u
  obtain ⟨H,a,_,d⟩ := hallar p r b
  exact ⟨H,a,d⟩

theorem equivalencia :
    (∀ x, 0<x → Copa.Llega x) ↔ (∀ x, 1<x → Terminal x → ∃ H, x<H ∧ Primero H x) := by
  constructor
  · intro f x g t
    obtain ⟨i,b⟩ := f x (by omega)
    exact (cubre g).mpr ⟨t,1,by omega,g,i,0,b⟩
  intro f x g
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x=1
    · exact ⟨0,e⟩
    by_cases t : Terminal x
    · obtain ⟨_,_,⟨y,r,b⟩,_⟩ := f x (by omega) t
      exact (CicloTecho.mismoFin r).mpr (ih y b (limites r).2.2.1)
    apply Classical.byContradiction
    intro z
    apply t
    intro y p
    have d := menor g p
    exact z ((CicloTecho.mismoFin (Red.baja g (Nat.le_refl _) p)).mpr (ih y d.2.1 d.1))

end CoberturaPrecio
#print axioms CoberturaPrecio.hallar
#print axioms CoberturaPrecio.libre
#print axioms CoberturaPrecio.cubre
#print axioms CoberturaPrecio.equivalencia
