/- La separación obliga al mismo lado a usar la bifurcación,
   incluidas las rutas de bajada antes de la última etiqueta. -/
import CorteLocalY
namespace BifurcacionGiroY
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales FuenteTerminal
open BifurcacionTerminal RedHuellas RaicesGrafo ComponenteTerminal

open GiroY SumideroTerminal

def Toca (H x a : Nat) := ∃ i, i≤H ∧ Ruta (iterar i x) a

def Dentro (L H x : Nat) (e : Nat → Nat) (P : Nat → Prop) :=
  ∀ k s, Usado L H (24*k+17) → Fuente k s → Toca H x (24*k+17) → (P s ↔ P (e (18*k+13)))

variable {L H x y a b s t : Nat} {e : Nat → Nat} {P : Nat → Prop}

theorem paso {a b : Nat} (u : Toca H x a) (q : Baja a b) : Toca H x b := by
  obtain ⟨i,g,h⟩ := u
  exact ⟨i,g,unir h (uno q)⟩

theorem ramas (f : Selector e) (c : Dentro L H x e P) (p : Usado L H a)
    (dentro : Toca H x a) (u : Hoja a s) (v : Hoja a t) : P s ↔ P t := by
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
      exact ih m (menor (usadoPos p) k).2.1 (bajar p k) (paso dentro k)
    have especial : ∀ {m n l o}, Especial a m n → Baja a n → Hoja m l → Hoja n o →
        (P l ↔ P o) := by
      rintro _ _ l o ⟨k,h,rfl,rfl⟩ t g q
      have y : Usado L H (24*k+17) := h ▸ p
      have u := f _ (by omega : 0<18*k+13)
      exact (c k l y g (h ▸ dentro)).trans (aux t u q)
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
    have ai : Toca H x (iterar i x) := ⟨i,b,mismo _⟩
    have aj : Toca H x (iterar (i+1) x) := ⟨_,l,mismo _⟩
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
    (ramas f c a ⟨i,l,mismo _⟩ (f _ (usadoPos a)) q)

theorem equivalencia (f : Selector e) (u : Admite L x) (g : Fuente a s)
    (v : ¬Hacia L H e s (e (18*a+13))) :
    (Hojas H x s ∧ Hojas H x (e (18*a+13))) ↔ Toca H x (24*a+17) := by
  constructor
  · rintro ⟨h,j⟩
    apply Classical.byContradiction
    intro r
    have y : Dentro L H x e (Hacia L H e s) := by
      intro k b w t q
      apply CorteLocalY.estable (show Flecha L H e b (e (18*k+13)) from ⟨k,w,t,rfl⟩)
      intro o
      subst b
      exact r ((FuenteTerminal.indice t g) ▸ q)
    have z := (lado f y u h).symm.trans (lado f y u j)
    have m := (cota (by omega : 0<16*a+11) (Classical.choose_spec g.1)).1
    have n := f (18*a+13) (by omega)
    have p := (cota (by omega : 0<18*a+13) (Classical.choose_spec n.1)).1
    rw [fija f m g.2,fija f p n.2] at z
    exact v (z.mp .fin)
  rintro ⟨i,k,o⟩
  have n := f (18*a+13) (by omega)
  exact ⟨⟨i,k,unir o (unir (uno (ramaR a)) g.1),g.2⟩,
    ⟨i,k,unir o (unir (uno (ramaD a)) n.1),n.2⟩⟩

end BifurcacionGiroY
#print axioms BifurcacionGiroY.equivalencia
