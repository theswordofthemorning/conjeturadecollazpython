import CodexBRedDePlazo
import CodexBRelojSinCota

/- Codex B · Un punto que ningún viajero ve antes del fin de
   su propia ventana atrae a toda la componente que lo toca.
   La longitud de las cadenas y el reloj del socio quedan libres. -/
namespace CodexBCorteDeLaRed
open Salidas (iterar sumar)
open CodexBEncuentroDieciseis (viajero grande continua)
open CodexBRedDePlazo
open CodexBRelojSinCota (vista)
attribute [local irreducible] Salidas.T iterar QuinceMenos.pendientes

def cubre (w : ℕ → ℕ) (x y : ℕ) := viajero x ∧ viajero y ∧
  ∃ i≤w x, ∃ j≤w y, iterar i x = iterar j y

def ve (z x : ℕ) := viajero x ∧ ∃ i, iterar i x=z

def corte (w : ℕ → ℕ) (z : ℕ) :=
  ∀ y, viajero y → ∀ j, iterar j y=z → w y≤j

def libre (D : ℕ) := corte (fun _=>D)

variable {x y z D i j : ℕ} {w : ℕ → ℕ} {E : ℕ → ℕ → Prop}

theorem invierte (u : cubre w x y) : cubre w y x := by
  obtain ⟨p,q,i,a,j,b,h⟩ := u
  exact ⟨q,p,j,b,i,a,h.symm⟩

theorem mueve (c : corte w z) (e : cubre w x y) (v : ve z x) : ve z y := by
  obtain ⟨p,q,i,a,j,_,f⟩ := e
  obtain ⟨_,n,g⟩ := v
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (a.trans (c _ p _ g))
  exact ⟨q,j+l,(continua f l).symm.trans g⟩

theorem igual (c : corte w z) (e : cubre w x y) : ve z x ↔ ve z y :=
  ⟨mueve c e,mueve c (invierte e)⟩

theorem conserva (a : ∀ {s t}, E s t → (ve z s ↔ ve z t))
    (r : Relation.EqvGen E x y) : ve z x ↔ ve z y := by
  induction r with
  | rel _ _ e => exact a e
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans k

theorem llega (p : viajero x) (c : libre D (iterar i x)) (u : grupo D x y) :
    viajero y ∧ ∃ j≥D, iterar j y = iterar i x := by
  have v := (conserva (E:=toca D) (fun a=>igual c a) u).mp ⟨p,i,rfl⟩
  obtain ⟨q,j,f⟩ := v
  exact ⟨q,j,c _ q _ f,f⟩

theorem antes (p : viajero x) (c : libre D (iterar i x)) (u : ¬minimo D x) :
    vista x i := by
  unfold minimo at u
  push Not at u
  obtain ⟨y,h,a⟩ := u
  obtain ⟨q,j,_,g⟩ := llega p c h
  exact ⟨y,lt_of_lt_of_le (by decide) (grande q),a,j,g⟩

theorem conserva_minimo (p : viajero x) (c : libre D (iterar i x))
    (a : ¬vista x i) : minimo D x := by
  by_contra h
  exact a (antes p c h)

end CodexBCorteDeLaRed
#print axioms CodexBCorteDeLaRed.igual
#print axioms CodexBCorteDeLaRed.llega
#print axioms CodexBCorteDeLaRed.antes
#print axioms CodexBCorteDeLaRed.conserva_minimo
