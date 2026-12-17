/- Flechas justificadas por el mismo prefijo. Los dos extremos se
   calculan en la primera y en la última fecha, respectivamente. -/
import UltimaHoja
namespace ExtremosPrefijo
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales FuenteTerminal
open PrioridadR ComponenteTerminal SumideroTerminal
open UltimaHoja (ultima)

def Local (H x s t : Nat) := ∃ n i, i≤H ∧ Ruta (iterar i x) (24*n+17) ∧
    Fuente n s ∧ t=inicial (18*n+13)

def Cerrada (H x : Nat) (P : Nat → Prop) :=
  ∀ s t, Local H x s t → P s → P t

inductive Tramo (H x s : Nat) : Nat → Prop where
  | inicio : Tramo H x s s
  | paso {a b : Nat} : Tramo H x s a → Local H x a b → Tramo H x s b

variable {L H x s t i : Nat} {P : Nat → Prop}

theorem propaga (h : Cerrada H x P) (k : i≤H) : Transmite P (iterar i x) :=
  fun n s w f => h s _ ⟨n,i,k,w,f,rfl⟩

theorem prefijo (g : 0<x) (c : Cerrada H x P) (w : P (inicial x))
    (k : i≤H) : P (inicial (iterar i x)) := by
  induction i with
  | zero => exact w
  | succ i ih =>
    rw [sumar i 1]
    change P (inicial (T (iterar i x)))
    have b : i≤H := by omega
    by_cases d : iterar i x%2=0
    · have h : Baja (iterar i x) (T (iterar i x)) := Or.inl ⟨d,by unfold T; rw [if_pos d]⟩
      exact ramas (positivo g _) (propaga c b) (ih b)
        (FechasTerminales.paso h (PrioridadR.selector _ (menor (positivo g _) h).1))
    have r : T (iterar i x)%3=2 ∧ 3*iterar i x+1=2*T (iterar i x) := by
      unfold T
      rw [if_neg d]
      omega
    rw [PrioridadR.inversa r.1 r.2]
    exact ih b

theorem subir (g : 0<x) (c : Cerrada H x P) (k : i≤H)
    (w : P (ultima (iterar i x))) : P (ultima (iterar H x)) := by
  suffices ∀ n, i+n≤H → P (ultima (iterar (i+n) x)) by
    have b := this (H-i) (by omega)
    rwa [show i+(H-i)=H by omega] at b
  intro n
  induction n with
  | zero => exact fun _ => w
  | succ n ih =>
    intro k'
    have l := ih (by omega)
    have p := propaga c k'
    rw [Nat.add_succ, sumar (i+n) 1] at p ⊢
    change P (ultima (T (iterar (i+n) x)))
    by_cases d : iterar (i+n) x%2=0
    · rw [UltimaHoja.par (positivo g _) d] at l
      unfold T
      rwa [if_pos d]
    exact UltimaHoja.subir (positivo (positivo g (i+n)) 1) p
      (FechasTerminales.impar (by omega)) l

theorem transmite (H x s : Nat) : Cerrada H x (Tramo H x s) :=
  fun _ _ h p => .paso p h

theorem extremos (g : 0<x) (h : Hojas H x s) :
    Tramo H x (inicial x) s ∧ Tramo H x s (ultima (iterar H x)) := by
  obtain ⟨i,k,v⟩ := h
  have b := transmite H x (inicial x)
  have c := transmite H x s
  exact ⟨ramas (positivo g i) (propaga b k) (prefijo g b .inicio k) v,
    subir g c k (UltimaHoja.final (positivo g i) (propaga c k) v .inicio)⟩

theorem puntas (f : Local H x s t) : Hojas H x s ∧ Hojas H x t := by
  obtain ⟨n,i,k,r,w,rfl⟩ := f
  have d := PrioridadR.selector (18*n+13) (by omega)
  exact ⟨⟨i,k,unir r (unir (uno (ramaR n)) w.1),w.2⟩,
    i,k,unir r (unir (uno (ramaD n)) d.1),d.2⟩

theorem exacto (g : 0<x) : Hojas H x s ↔ Tramo H x (inicial x) s := by
  refine ⟨fun h => (extremos g h).1,?_⟩
  intro p
  cases p with
  | inicio => exact ⟨0,Nat.zero_le _,PrioridadR.selector x g⟩
  | paso _ f => exact (puntas f).2

theorem red (a : Admite L x) (p : Tramo H x s t) : Hacia L H inicial t s := by
  induction p with
  | inicio => exact .fin
  | paso _ f ih =>
    obtain ⟨n,i,k,r,w,rfl⟩ := f
    exact EncuentroFlechas.seguir ih (.paso ⟨n,⟨x,i,a,k,r⟩,w,rfl⟩ .fin)

theorem comparables (a : Admite L x) (p : Hojas H x s) (q : Hojas H x t) :
    Hacia L H inicial t s ∨ Hacia L H inicial s t :=
  EncuentroFlechas.comparar (red a ((exacto (admitePos a)).mp p))
    (red a ((exacto (admitePos a)).mp q))

end ExtremosPrefijo
#print axioms ExtremosPrefijo.extremos
#print axioms ExtremosPrefijo.puntas
#print axioms ExtremosPrefijo.exacto
#print axioms ExtremosPrefijo.comparables
