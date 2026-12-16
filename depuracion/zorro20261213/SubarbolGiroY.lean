/- Versión local de ComponenteTerminal.ramas y prefijo. Para un solo
   lado basta comprobar la propiedad en flechas con ambas puntas en él. -/
import VisitaGiroY
import ParesTerminales
namespace SubarbolGiroY
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales FuenteTerminal
open BifurcacionTerminal RedHuellas RaicesGrafo ComponenteTerminal

def Dentro (L H x : Nat) (e : Nat → Nat) (P : Nat → Prop) :=
  ∀ s t, Flecha L H e s t → Hojas H x s → Hojas H x t → (P s ↔ P t)

variable {L H x y a b s t : Nat} {e : Nat → Nat} {P : Nat → Prop}

theorem ramas (f : Selector e) (c : Dentro L H x e P) (p : Usado L H a)
    (dentro : ∀ w, Hoja a w → Hojas H x w) (u : Hoja a s) (v : Hoja a t) : P s ↔ P t := by
  induction a using Nat.strongRecOn generalizing s t with
  | ind a ih =>
    by_cases z : Terminal a
    · have h : ∀ b, Hoja a b → b=a := by
        rintro b ⟨⟨n,w⟩,_⟩
        cases w with
        | fin => rfl
        | paso y _ => exact False.elim (z _ y)
      rw [h s u,h t v]
    obtain ⟨d,w⟩ := Classical.byContradiction (fun q : ¬∃ d, Baja a d =>
      z fun d h => q ⟨d,h⟩)
    obtain ⟨b,r,i⟩ := abrir w u
    obtain ⟨b',r',j⟩ := abrir w v
    have aux : ∀ {m l o}, Baja a m → Hoja m l → Hoja m o → (P l ↔ P o) := by
      intro m l o k
      exact ih m (menor (usadoPos p) k).2.1 (bajar p k) (fun _ z => dentro _ (FechasTerminales.paso k z))
    have especial : ∀ {m n l o}, Especial a m n → Baja a n → Hoja m l → Hoja n o →
        (P l ↔ P o) := by
      rintro _ _ l o ⟨k,h,rfl,rfl⟩ t g q
      have y : Usado L H (24*k+17) := h ▸ p
      have u := f _ (by omega : 0<18*k+13)
      have j := dentro l (FechasTerminales.paso (by rw [h];exact ramaR k) g)
      have i := dentro _ (FechasTerminales.paso t u)
      exact (c l _ ⟨k,y,g,rfl⟩ j i).trans (aux t u q)
    rcases dos r r' with ⟨m,h,h'⟩|q|q
    · have g : 0<m := (cota (usadoPos (bajar p r)) (Classical.choose_spec h)).1
      obtain ⟨l,z',fin⟩ := hay g
      exact (aux r i ⟨unir h z',fin⟩).trans (aux r' ⟨unir h' z',fin⟩ j)
    · exact especial q r' i j
    exact (especial q r j i).symm

theorem prefijo (f : Selector e) (c : Dentro L H x e P) (u : Admite L x)
    (i : Nat) (l : i≤H) : P (e x) ↔ P (e (iterar i x)) := by
  have usado : ∀ j, j≤H → Usado L H (iterar j x) :=
    fun j t => ⟨x,j,u,t,mismo _⟩
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    have b : i≤H := by omega
    apply (ih b).trans
    have p := usado i b
    have q := usado (i+1) l
    have ai : ∀ w, Hoja (iterar i x) w → Hojas H x w := fun _ z => ⟨i,b,z⟩
    have aj : ∀ w, Hoja (iterar (i+1) x) w → Hojas H x w := fun _ z => ⟨_,l,z⟩
    rw [sumar i 1] at q aj ⊢
    change Usado L H (T (iterar i x)) at q
    have g := f _ (usadoPos p)
    have h := f _ (usadoPos q)
    by_cases t : iterar i x%2=0
    · have r : Baja (iterar i x) (T (iterar i x)) :=
        Or.inl ⟨t,by unfold T; rw [if_pos t]⟩
      exact ramas f c p ai g (FechasTerminales.paso r h)
    exact ramas f c q aj (FechasTerminales.paso (impar (by omega)) g) h

theorem lado (f : Selector e) (c : Dentro L H x e P) (u : Admite L x)
    (v : Hojas H x s) : P (e x) ↔ P (e s) := by
  obtain ⟨i,l,q⟩ := v
  have a : Usado L H (iterar i x) := ⟨x,i,u,l,mismo _⟩
  have b := (cota (usadoPos a) (Classical.choose_spec q.1)).1
  rw [fija f b q.2]
  exact (prefijo f c u i l).trans
    (ramas f c a (fun _ z => ⟨i,l,z⟩) (f _ (usadoPos a)) q)

end SubarbolGiroY
#print axioms SubarbolGiroY.ramas
#print axioms SubarbolGiroY.lado
