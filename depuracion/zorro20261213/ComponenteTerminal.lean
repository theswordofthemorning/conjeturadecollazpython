/- Cualquier selector fijo de una hoja sirve para conservar componentes.
   Cada 24n+17 visitado por bajadas da sólo una flecha. -/
import BifurcacionTerminal
namespace ComponenteTerminal
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales FuenteTerminal
open BifurcacionTerminal RedHuellas RaicesGrafo

def Admite (L x : Nat) := ∃ k, k<L ∧ Lado k x
def Usado (L H a : Nat) :=
  ∃ x i, Admite L x ∧ i≤H ∧ Ruta (iterar i x) a
def Selector (e : Nat → Nat) := ∀ a, 0<a → Hoja a (e a)
def Flecha (L H : Nat) (e : Nat → Nat) (s t : Nat) :=
  ∃ n, Usado L H (24*n+17) ∧ Fuente n s ∧ e (18*n+13)=t
def Respeta (L H : Nat) (e : Nat → Nat) (P : Nat → Prop) :=
  ∀ s t, Flecha L H e s t → (P s ↔ P t)

variable {L H x y a b s t : Nat} {e : Nat → Nat} {P : Nat → Prop}

theorem admitePos (u : Admite L x) : 0<x := by
  obtain ⟨_,_,l⟩ := u
  exact positivoLado l

theorem usadoPos (p : Usado L H a) : 0<a := by
  obtain ⟨x,i,u,_,_,h⟩ := p
  exact (cota (positivo (admitePos u) i) h).1

theorem bajar (p : Usado L H a) (r : Baja a b) : Usado L H b := by
  obtain ⟨x,i,u,j,t⟩ := p
  exact ⟨x,i,u,j,unir t (uno r)⟩

theorem unica (p : Flecha L H e s a) (q : Flecha L H e s b) : a=b := by
  obtain ⟨n,_,h,rfl⟩ := p
  obtain ⟨m,_,r,rfl⟩ := q
  rw [indice h r]

theorem fija (f : Selector e) (g : 0<a) (r : Terminal a) : e a=a := by
  obtain ⟨⟨n,t⟩,_⟩ := f a g
  generalize e a = b at t ⊢
  cases t with
  | fin => rfl
  | paso h _ => exact False.elim (r _ h)

theorem ramas (f : Selector e) (c : Respeta L H e P) (p : Usado L H a)
    (u : Hoja a s) (v : Hoja a t) : P s ↔ P t := by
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
      exact ih m (menor (usadoPos p) k).2.1 (bajar p k)
    have especial : ∀ {m n l o}, Especial a m n → Baja a n → Hoja m l → Hoja n o →
        (P l ↔ P o) := by
      rintro _ _ l o ⟨k,h,rfl,rfl⟩ t g q
      have y : Usado L H (24*k+17) := h ▸ p
      exact (c l _ ⟨k,y,g,rfl⟩).trans (aux t (f _ (by omega)) q)
    rcases dos r r' with ⟨m,h,h'⟩|q|q
    · have g : 0<m := (cota (usadoPos (bajar p r)) (Classical.choose_spec h)).1
      obtain ⟨l,z',fin⟩ := hay g
      exact (aux r i ⟨unir h z',fin⟩).trans (aux r' ⟨unir h' z',fin⟩ j)
    · exact especial q r' i j
    exact (especial q r j i).symm

theorem prefijo (f : Selector e) (c : Respeta L H e P) (u : Admite L x)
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
    rw [sumar i 1] at q ⊢
    change Usado L H (T (iterar i x)) at q
    have g := f _ (usadoPos p)
    have h := f _ (usadoPos q)
    by_cases t : iterar i x%2=0
    · have r : Baja (iterar i x) (T (iterar i x)) :=
        Or.inl ⟨t,by unfold T; rw [if_pos t]⟩
      exact ramas f c p g (FechasTerminales.paso r h)
    exact ramas f c q (FechasTerminales.paso (impar (by omega)) g) h

theorem red (f : Selector e) (c : Respeta L H e P) (p : Red L H x y) :
    P (e x) ↔ P (e y) := by
  induction p with
  | @hoja k x s g h v =>
    obtain ⟨i,l,q⟩ := v
    have u : Admite L x := ⟨k,g,h⟩
    have a : Usado L H (iterar i x) := ⟨x,i,u,l,mismo _⟩
    have b := (cota (usadoPos a) (Classical.choose_spec q.1)).1
    rw [fija f b q.2]
    exact (prefijo f c u i l).trans (ramas f c a (f _ (usadoPos a)) q)
  | vuelta _ ih => exact ih.symm
  | unir _ _ ih ij => exact ih.trans ij

theorem enlace (f : Selector e) (p : Flecha L H e s t) : Red L H s t := by
  obtain ⟨n,⟨x,i,⟨k,h,l⟩,b,r⟩,g,rfl⟩ := p
  have d := f (18*n+13) (by omega)
  exact .unir (.vuelta (.hoja h l ⟨i,b,unir r (unir (uno (ramaR n)) g.1),g.2⟩))
    (.hoja h l ⟨i,b,unir r (unir (uno (ramaD n)) d.1),d.2⟩)

inductive Misma (L H : Nat) (e : Nat → Nat) : Nat → Nat → Prop where
  | igual (s : Nat) : Misma L H e s s
  | paso {s t : Nat} : Flecha L H e s t → Misma L H e s t
  | vuelta {s t : Nat} : Misma L H e s t → Misma L H e t s
  | suma {s t u : Nat} : Misma L H e s t → Misma L H e t u → Misma L H e s u

theorem ampliar (f : Selector e) (p : Red L H x s) (v : Misma L H e s t) :
    Red L H x t := by
  have aux : ∀ a b, Misma L H e a b → a=b ∨ Red L H a b := by
    intro a b q
    induction q with
    | igual => exact Or.inl rfl
    | paso h => exact Or.inr (enlace f h)
    | vuelta _ ih => exact ih.imp Eq.symm Red.vuelta
    | suma _ _ ih ij =>
      rcases ih with rfl|i
      · exact ij
      rcases ij with rfl|j
      · exact Or.inr i
      exact Or.inr (.unir i j)
  rcases aux _ _ v with rfl|q
  · exact p
  exact .unir p q

theorem equivalencia (f : Selector e) (u : Admite L x) (v : Admite L y) :
    Red L H x y ↔ Misma L H e (e x) (e y) := by
  constructor
  · intro p
    have c : Respeta L H e (Misma L H e (e x)) := by
      intro s t q
      exact ⟨fun d => .suma d (.paso q),fun d => .suma d (.vuelta (.paso q))⟩
    exact (red f c p).mp (.igual _)
  intro p
  have r : ∀ a, Admite L a → Red L H a (e a) := by
    rintro a ⟨k,g,h⟩
    exact .hoja g h ⟨0,Nat.zero_le _,f _ (positivoLado h)⟩
  exact .unir (ampliar f (r x u) p) (.vuelta (r y v))

#print axioms unica
#print axioms ramas
#print axioms red
#print axioms equivalencia
end ComponenteTerminal
