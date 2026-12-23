import CodexBRedPorPrimerCorte

/- Codex B · En la ventana de D las aristas de la órbita
   disponibles son exactamente z → T z para los z vistos antes
   de D por algún viajero. La clausura se lee como primer corte. -/
namespace CodexBVentanaPorCortes
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedDePlazo (toca grupo)
open CodexBRedPorPrimerCorte (junto alcanza sigue)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {D E x y z i j : ℕ}

def visto (D z : ℕ) := ∃ w, viajero w ∧ ∃ i<D, iterar i w=z

def cubre (D x z : ℕ) := ∃ w, grupo D x w ∧ viajero w ∧ ∃ i≤D, iterar i w=z

theorem contiene (p : viajero x) (h : i≤D) : sigue (visto D) x i :=
  fun k l=>⟨x,p,k,l.trans_le h,rfl⟩

theorem toca_junto (a : toca D x y) : junto (visto D) x y := by
  obtain ⟨p,q,i,l,j,u,g⟩ := a
  exact ⟨_,⟨i,contiene p l,g⟩,j,contiene q u,rfl⟩

theorem desde_grupo (g : grupo D x y) : junto (visto D) x y := by
  induction g with
  | rel _ _ e => exact toca_junto e
  | refl => exact (CodexBRedPorPrimerCorte.equivalencia _).refl _
  | symm _ _ _ h => exact CodexBRedPorPrimerCorte.invierte h
  | trans _ _ _ _ _ f g => exact CodexBRedPorPrimerCorte.transitiva f g

theorem un_paso (a : cubre D x z) (b : visto D z) : cubre D x (T z) := by
  obtain ⟨w,g,p,i,l,e⟩ := a
  obtain ⟨v,q,j,h,f⟩ := b
  have t : toca D w v := ⟨p,q,i,l,j,h.le,e.trans f.symm⟩
  exact ⟨v,.trans _ _ _ g (.rel _ _ t),q,j+1,h,by rw [sumar,f,iterar,iterar]⟩

theorem llega (p : viajero x) (h : sigue (visto D) x i) : cubre D x (iterar i x) := by
  induction i with
  | zero => exact ⟨x,.refl _,p,0,Nat.zero_le _,rfl⟩
  | succ i ih =>
    rw [sumar,iterar,iterar]
    exact un_paso (ih (CodexBRedPorPrimerCorte.quedan h (by omega))) (h i (by omega))

theorem lee (a : cubre D x z) (b : cubre D y z) : grupo D x y := by
  obtain ⟨v,g,p,i,h,e⟩ := a
  obtain ⟨w,u,q,j,l,f⟩ := b
  have t : toca D v w := ⟨p,q,i,h,j,l,e.trans f.symm⟩
  exact .trans _ _ _ g (.trans _ _ _ (.rel _ _ t) (.symm _ _ u))

theorem exacta (p : viajero x) (q : viajero y) :
    grupo D x y ↔ junto (visto D) x y := by
  refine ⟨desde_grupo,?_⟩
  rintro ⟨z,⟨i,a,e⟩,j,b,f⟩
  have g := llega p a
  have h := llega q b
  rw [e] at g
  rw [f] at h
  exact lee g h

theorem misma (g : grupo D x y) : Identicos x y := by
  obtain ⟨_,⟨i,_,e⟩,j,_,f⟩ := desde_grupo g
  exact (CodexBIdentidad.shortcut _ _).mpr ⟨i,j,e.trans f.symm⟩

theorem aumenta (l : D≤E) (g : grupo D x y) : grupo E x y := by
  induction g with
  | rel _ _ a =>
    obtain ⟨p,q,i,u,j,v,h⟩ := a
    exact .rel _ _ ⟨p,q,i,u.trans l,j,v.trans l,h⟩
  | refl => exact .refl _
  | symm _ _ _ a => exact .symm _ _ a
  | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

end CodexBVentanaPorCortes
#print axioms CodexBVentanaPorCortes.un_paso
#print axioms CodexBVentanaPorCortes.exacta
#print axioms CodexBVentanaPorCortes.misma
#print axioms CodexBVentanaPorCortes.aumenta
