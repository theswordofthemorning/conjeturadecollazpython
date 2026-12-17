/- Inyectar las hojas de la inducción en índices izquierdos de una
   franja, sin acumular multiplicidad por longitud ni por camino. -/
import TrasladoCono
namespace FranjaCono
open Salidas Copa RaicesGrafo TerminalesHuella RedHuellas IndiceOnce.Conos TrasladoCono

variable {L H n a y l : Nat}

def Banda (L H y n l : Nat) :=
  n<4*(9*l+2) ∧ Red L H y (9*l+2)

noncomputable def contar (f : Nat → Prop) : Nat → Nat
  | 0 => 0
  | i+1 => contar f i + Uno (f i)

noncomputable def masa (L H y n : Nat) := contar (Banda L H y n) L
noncomputable def parte (L H y n a : Nat) :=
  contar (fun i => Banda L H y n i ∧ Visita (9*i+2) a) L

theorem positivo {f : Nat → Prop} (h : f l) (u : l<L) : 0<contar f L := by
  induction L with
  | zero => omega
  | succ i ih =>
    rw [contar]
    by_cases z : i=l
    · subst i; simp [Uno,h]
    have := ih (by omega)
    omega

theorem incluir {f g : Nat → Prop} (p : ∀ i, f i → g i) (k : Nat) :
    contar f k ≤ contar g k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [contar,contar]
    apply Nat.add_le_add ih
    by_cases q : f k
    · simp [Uno,q,p k q]
    simp [Uno,q]

theorem separar (f : Nat → Prop) (h : Raiz a) (k : Nat) :
    contar (fun i => f i ∧ Visita (9*i+2) (4*a)) k +
    Activa a * contar (fun i => f i ∧ Visita (9*i+2) (Hija a)) k ≤
    contar (fun i => f i ∧ Visita (9*i+2) a) k := by
  induction k with
  | zero => simp [contar]
  | succ k ih =>
    rw [contar,contar,contar,Nat.mul_add]
    by_cases j : f k
    · have := aporte (x:=9*k+2) h
      simp only [j,true_and]
      omega
    simp only [j,false_and,show Uno False=0 by simp [Uno]]
    omega

theorem suma (h : Raiz a) :
    parte L H y n (4*a) + Activa a * parte L H y n (Hija a) ≤ parte L H y n a :=
  separar _ h _

theorem extremo (h : Raiz a) (z : a≤n) (r : n<4*a) (b : 16*n<9*L+2)
    (e : Enlace L H y a) : 0<parte L H y n a := by
  obtain ⟨i,p,g⟩ := RegresoTotal.volver h.2.1
  have m := g.2.2
  have u : a≤9*i+2 ∧ 9*i+2≤16*a := by
    have := g.1
    rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl <;> omega
  have d : i<L := by omega
  have w : Dentro L H (9*i+2) a := by
    intro s q
    apply RedHuellas.Red.hoja (l:=i) d (.inl rfl)
    refine ⟨0,Nat.zero_le _,?_⟩
    change Hoja (9*i+2) s
    rw [m]
    have := g.1
    rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl
    · simpa using q
    · rw [show 4^1*a=2*(2*a) by omega]
      exact RedSinPlazo.doble (RedSinPlazo.doble q)
    rw [show 4^2*a=2*(2*(2*(2*a))) by omega]
    exact RedSinPlazo.doble (RedSinPlazo.doble (RedSinPlazo.doble (RedSinPlazo.doble q)))
  apply positivo _ d
  exact ⟨⟨by omega,.vuelta (e _ w)⟩,2*p,(RegresoTotal.previo g).1⟩

end FranjaCono
#print axioms FranjaCono.positivo
#print axioms FranjaCono.incluir
#print axioms FranjaCono.separar
#print axioms FranjaCono.suma
#print axioms FranjaCono.extremo
