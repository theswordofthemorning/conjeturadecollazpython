/- Variante de ComponenteTerminal para dos historias simultáneas.
   Una bifurcación se permite si caben todas las hojas de la rama D. -/
import SalidaTerminal
namespace HojasComunes
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales FuenteTerminal
open BifurcacionTerminal RedHuellas RaicesGrafo ComponenteTerminal

def Cabe (C : Nat → Prop) (a : Nat) := ∀ s, Hoja a s → C s
def Arco (e : Nat → Nat) (C : Nat → Prop) (s t : Nat) :=
  ∃ n, Fuente n s ∧ Cabe C (18*n+13) ∧ e (18*n+13)=t
def Conserva (e : Nat → Nat) (C P : Nat → Prop) :=
  ∀ s t, Arco e C s t → (P s ↔ P t)
inductive Hacia (e : Nat → Nat) (C : Nat → Prop) (s : Nat) : Nat → Prop where
  | fin : Hacia e C s s
  | paso {a b : Nat} : Arco e C a b → Hacia e C s b → Hacia e C s a

variable {L H x y a b s t n : Nat} {e : Nat → Nat} {C P : Nat → Prop}

theorem constante (f : Fuente n s) (p : ¬Cabe C (18*n+13)) (e : Nat → Nat) :
    Conserva e C (Hacia e C s) := by
  intro a b h
  constructor
  · intro r
    cases r with
    | fin =>
      obtain ⟨j,u,w,_⟩ := h
      rw [indice u f] at w
      exact False.elim (p w)
    | paso g v =>
      obtain ⟨i,j,_,rfl⟩ := h
      obtain ⟨m,l,_,rfl⟩ := g
      rw [indice j l]
      exact v
  exact Hacia.paso h

theorem bajar (p : Cabe C a) (k : Baja a b) : Cabe C b :=
  fun _ z => p _ (FechasTerminales.paso k z)

theorem ramas (f : Selector e) (c : Conserva e C P) (pos : 0<a) (p : Cabe C a)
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
      exact ih m (menor pos k).2.1 (menor pos k).1 (bajar p k)
    have especial : ∀ {m n l o}, Especial a m n → Baja a n → Hoja m l → Hoja n o →
        (P l ↔ P o) := by
      rintro _ _ l o ⟨k,h,rfl,rfl⟩ t g q
      have y := bajar p t
      exact (c l _ ⟨k,g,y,rfl⟩).trans (aux t (f _ (by omega)) q)
    rcases dos r r' with ⟨m,h,h'⟩|q|q
    · have g : 0<m := (cota (menor pos r).1 (Classical.choose_spec h)).1
      obtain ⟨l,z',fin⟩ := hay g
      exact (aux r i ⟨unir h z',fin⟩).trans (aux r' ⟨unir h' z',fin⟩ j)
    · exact especial q r' i j
    exact (especial q r j i).symm

theorem prefijo (f : Selector e) (c : Conserva e C P) (u : 0<x)
    (i : Nat) (l : ∀ j, j≤i → Cabe C (iterar j x)) : P (e x) ↔ P (e (iterar i x)) := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    apply (ih fun j k => l j (by omega)).trans
    have p := l i (by omega)
    have q := l (i+1) (by omega)
    rw [sumar i 1] at q ⊢
    change Cabe C (T (iterar i x)) at q
    have g := positivo u i
    have h : 0<T (iterar i x) := positivo g 1
    by_cases t : iterar i x%2=0
    · have r : Baja (iterar i x) (T (iterar i x)) :=
        Or.inl ⟨t,by unfold T; rw [if_pos t]⟩
      exact ramas f c g p (f _ g) (FechasTerminales.paso r (f _ h))
    exact ramas f c h q (FechasTerminales.paso (impar (by omega)) (f _ g)) (f _ h)

theorem red (f : Selector e) (c : Conserva e C P) (p : Red L H x y)
    (d : ∀ z, Red L H x z → C z) : P (e x) ↔ P (e y) := by
  induction p with
  | @hoja k x s g h v =>
    obtain ⟨i,l,q⟩ := v
    have u : 0<x := positivoLado h
    have a : ∀ j, j≤i → Cabe C (iterar j x) :=
      fun j w z r => d z (.hoja g h ⟨j,by omega,r⟩)
    have b := (cota (positivo u i) (Classical.choose_spec q.1)).1
    rw [fija f b q.2]
    exact (prefijo f c u i a).trans
      (ramas f c (positivo u i) (a i (Nat.le_refl _)) (f _ (positivo u i)) q)
  | vuelta r ih => exact (ih (fun _ w => d _ (.unir (.vuelta r) w))).symm
  | unir r _ ih ij => exact (ih d).trans (ij (fun _ w => d _ (.unir r w)))

end HojasComunes
#print axioms HojasComunes.constante
#print axioms HojasComunes.prefijo
#print axioms HojasComunes.red
