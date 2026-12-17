/- Las prolongaciones de dos lados de una misma componente son
   comparables aun antes de identificar los otros terminales antiguos. -/
import HojasComunes
namespace OrdenHuellas
open Salidas TerminalesHuella FuenteTerminal RedHuellas RaicesGrafo
open HojasComunes SumideroTerminal SalidaTerminal
variable {L H i j n s x y : Nat} {C B P : Nat → Prop}

def Huella (B : Nat → Prop) (x i t : Nat) := B t ∨ Hojas i x t
def Incluida (A B : Nat → Prop) := ∀ t, A t → B t
def Comun (B : Nat → Prop) (x i y j t : Nat) :=
  Huella B x i t ∧ Huella B y j t

theorem sale (p : 0<x) (h : Cabe C x) (f : ¬Cabe C (iterar i x)) :
    ∃ n s, Fuente n s ∧ ¬Cabe C (18*n+13) ∧
      (∀ P, Conserva elegir C P → (P (elegir x) ↔ P s)) ∧
      (∀ u, Hoja (18*n+13) u → Hojas i x u) ∧
      ((∀ k, k<i → Cabe C (iterar k x)) →
        ∀ t, Hoja (iterar i x) t → C t ∨ Hoja (18*n+13) t) := by
  obtain ⟨m,b,g,k⟩ := minimo (P:=fun j => ¬Cabe C (iterar j x)) f
  cases m with
  | zero => exact False.elim (g h)
  | succ m =>
    have l : ∀ j, j≤m → Cabe C (iterar j x) :=
      fun j r => Classical.byContradiction (k j (by omega))
    have a := l m (by omega)
    rw [sumar m 1] at g
    change ¬Cabe C (T (iterar m x)) at g
    have v : FechasTerminales.Nueva (iterar m x) := by
      apply Classical.byContradiction
      intro t
      exact g (fun s u => a s (Classical.byContradiction (fun d => t ⟨s,u,d⟩)))
    obtain ⟨n,w⟩ := SalidaTerminal.existe (positivo p m) v
    obtain ⟨s,r⟩ := hay (a:=16*n+11) (by omega)
    refine ⟨n,s,r,?_,?_,?_,?_⟩
    · intro u
      apply g
      intro t z
      rcases ((forma w).2 t).mp z with q|q
      · exact a t q
      exact u t q
    · intro P z
      exact (prefijo selector z p m l).trans
        (ramas selector z (positivo p m) a (selector _ (positivo p m)) ((forma w).1 _ r))
    · intro u t
      refine ⟨m+1,b,?_⟩
      rw [sumar m 1]
      exact ((forma w).2 u).mpr (.inr t)
    intro antes t z
    have eq : m+1=i := by
      apply Nat.le_antisymm b
      apply Nat.le_of_not_gt
      intro v
      apply g
      have q := antes _ v
      rw [sumar m 1] at q
      exact q
    rw [← eq,sumar m 1] at z
    exact Or.imp_left (a t) (((forma w).2 t).mp z)

theorem unico (p : Fuente n s) (g : ¬Cabe C (18*n+13))
    (z : HojasComunes.Hacia elegir C x s) : s=x := by
  cases z with
  | fin => rfl
  | paso r _ =>
    obtain ⟨m,q,l,_⟩ := r
    rw [indice q p] at l
    exact False.elim (g l)

theorem orden (p : 0<x) (q : 0<y) (a : Cabe B x) (b : Cabe B y)
    (enlace : ∀ C P, Incluida B C → Conserva elegir C P → (P (elegir x) ↔ P (elegir y)))
    (i j : Nat) :
    Incluida (Huella B x i) (Huella B y j) ∨ Incluida (Huella B y j) (Huella B x i) := by
  let C := Comun B x i y j
  have d : Incluida B C := fun _ z => ⟨.inl z,.inl z⟩
  apply Classical.byContradiction
  intro f
  have r : ∃ m, m≤i ∧ ¬Cabe C (iterar m x) := by
    apply Classical.byContradiction
    intro h
    apply f
    left
    rintro t (v|⟨m,u,w⟩)
    · exact .inl v
    have e : Cabe C (iterar m x) := Classical.byContradiction fun e => h ⟨m,u,e⟩
    exact (e t w).2
  have t : ∃ m, m≤j ∧ ¬Cabe C (iterar m y) := by
    apply Classical.byContradiction
    intro h
    apply f
    right
    rintro t (v|⟨m,u,w⟩)
    · exact .inl v
    have e : Cabe C (iterar m y) := Classical.byContradiction fun e => h ⟨m,u,e⟩
    exact (e t w).1
  obtain ⟨k,li,sx⟩ := r
  obtain ⟨l,lj,sy⟩ := t
  obtain ⟨n,s,o,h,u,v,_⟩ := sale p (fun t z => d t (a t z)) sx
  obtain ⟨m,w,e,h2,r,t,_⟩ := sale q (fun t z => d t (b t z)) sy
  have c := HojasComunes.constante o h elegir
  have yx := ((u _ c).symm.trans ((enlace C _ d c).trans (r _ c))).mp .fin
  have eq := unico e h2 yx
  subst w
  have eq := indice e o
  subst m
  apply h
  intro z lz
  obtain ⟨i',i1,i2⟩ := v z lz
  obtain ⟨j',j1,j2⟩ := t z lz
  exact ⟨.inr ⟨i',by omega,i2⟩,.inr ⟨j',by omega,j2⟩⟩

def Miembro (L H z x : Nat) := ComponenteTerminal.Admite L x ∧ Red L H z x

variable {z : Nat}
theorem inicial (a : Miembro L H z x) : Cabe (Red L H z) x := by
  obtain ⟨⟨l,h,p⟩,q⟩ := a
  exact fun _ u => .unir q (.hoja h p ⟨0,Nat.zero_le _,u⟩)

theorem comparar (a : Miembro L H z x) (b : Miembro L H z y) (i j : Nat) :
    Incluida (Huella (Red L H z) x i) (Huella (Red L H z) y j) ∨
    Incluida (Huella (Red L H z) y j) (Huella (Red L H z) x i) := by
  apply orden (ComponenteTerminal.admitePos a.1) (ComponenteTerminal.admitePos b.1)
    (inicial a) (inicial b) _ i j
  intro C P d c
  exact HojasComunes.red selector c (.unir a.2.vuelta b.2)
    (fun _ w => d _ (.unir a.2 w))

theorem base (a : Miembro L H 1 x) (i : Nat) : Cabe (Red L H 1) (iterar i x) := by
  apply Classical.byContradiction
  intro r
  obtain ⟨n,s,o,h,u,_⟩ := sale (ComponenteTerminal.admitePos a.1) (inicial a) r
  have c := HojasComunes.constante o h elegir
  have v := HojasComunes.red selector c a.2 (fun _ w => w)
  have t := (v.trans (u _ c)).mpr .fin
  have tr : Terminal 1 := fun b w => by unfold VecinasPrefijo.Baja at w; omega
  rw [ComponenteTerminal.fija selector (by decide : 0<1) tr] at t
  generalize eq : 1=b at t
  cases t with
  | fin => have := (valor o).2; omega
  | paso f _ =>
    obtain ⟨m,p,_⟩ := f
    have := (valor p).2
    omega

theorem maximo (l : List (Nat × Nat)) (h : ∀ a ∈ l, Miembro L H z a.1)
    (p : l≠[]) :
    ∃ a ∈ l, ∀ b ∈ l, Incluida (Huella (Red L H z) b.1 b.2)
      (Huella (Red L H z) a.1 a.2) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp h
    by_cases w : l=[]
    · subst l
      exact ⟨a,by simp,by simp [Incluida]⟩
    obtain ⟨b,t,r⟩ := ih v w
    rcases comparar u (v b t) a.2 b.2 with f|f
    · exact ⟨b,by simp [t],List.forall_mem_cons.mpr ⟨f,r⟩⟩
    exact ⟨a,by simp,List.forall_mem_cons.mpr
      ⟨fun _ e => e,fun k m j e => f j (r k m j e)⟩⟩

end OrdenHuellas
#print axioms OrdenHuellas.orden
#print axioms OrdenHuellas.comparar
#print axioms OrdenHuellas.base
#print axioms OrdenHuellas.maximo
