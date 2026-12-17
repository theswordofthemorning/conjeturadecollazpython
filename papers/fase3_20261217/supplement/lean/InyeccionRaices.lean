/- Cada fallo con los dos extremos atendidos elimina para siempre
   una raíz distinta. Se permite que el plazo aumente con el índice. -/
import CincoContactos

namespace InyeccionRaices
open Salidas GrafoAnteriores RaicesGrafo CincoContactos

def Viva (k H l : Nat) := l<k ∧ ¬BajoEnRed k H (9*l+2) ∧
    ∀ m, m<l → ¬Conecta k H (9*l+2) (9*m+2)

def Aislada (H l : Nat) := ∀ b, Lado l b → ¬Contacto H l b
def Alta (k H l : Nat) := ∀ b, Lado l b → ∀ i, i≤H → 9*k+2<12*(iterar i b+1)
def Retiro (k H l : Nat) := Viva k H l ∧
    ∀ K J, k<K → H≤J → ¬Viva K J l

def Atendido (k H a : Nat) := Contacto H k a ∨ BajoEnRed k H a
def Falla (k H : Nat) := Atendido k H (9*k+2) ∧ Atendido k H (81*k+20) ∧
    ¬Conecta k H (9*k+2) (81*k+20) ∧ ¬Dos k H

theorem ampliar {k H K J a b : Nat} (p : k≤K) (q : H≤J)
    (c : Conecta k H a b) : Conecta K J a b := by
  induction c with
  | tramo u v w => exact Conecta.tramo (Nat.le_trans u p) (Nat.le_trans v q) w
  | previo u => exact Conecta.previo (Nat.lt_of_lt_of_le u p)
  | invertir _ ih => exact ih.invertir
  | sumar _ _ ih ij => exact ih.sumar ij

theorem conservar {k H K J a : Nat} (p : k≤K) (q : H≤J)
    (c : BajoEnRed k H a) : BajoEnRed K J a := by
  obtain ⟨z,e,g,w⟩ := c
  exact ⟨z,ampliar p q e,g,by omega⟩

theorem izquierdo {m k H a : Nat} (p : m<k) (f : Lado m a) : Conecta k H a (9*m+2) := by
  rcases f with rfl|rfl
  · exact Conecta.tramo (Nat.le_of_lt p) (Nat.zero_le H) (Or.inl rfl)
  · exact (Conecta.previo p).invertir

theorem origen {k H l : Nat} (r : Viva k H l) :
    l<k ∧ k≤12*l+3 ∧ Aislada H l ∧ Alta k H l := by
  obtain ⟨g,u,w⟩ := r
  have s : Alta k H l := by
    intro b v i j
    have c := (izquierdo (H:=H) g v).invertir.sumar (Conecta.tramo (Nat.le_of_lt g) j v)
    have t : 0<iterar i b := by
      clear c j
      induction i with
      | zero =>
        change 0<b
        unfold Lado at v
        omega
      | succ i ih =>
        rw [sumar i 1]
        change 0<T (iterar i b)
        unfold T; split <;> omega
    exact Nat.lt_of_not_ge (fun e => u ⟨_,c,t,e⟩)
  have y := s _ (Or.inl rfl) 0 (Nat.zero_le H)
  change 9*k+2<12*(9*l+2+1) at y
  refine ⟨g,by omega,?_,s⟩
  rintro b v ⟨m,d,i,j,f,t,m1,m2,z⟩
  have c := acceso (k:=k) ⟨l,by omega,v⟩ ⟨m,by omega,t⟩ m1 m2 z
  exact w m f (((izquierdo g v).invertir.sumar c).sumar (izquierdo (by omega : m<k) t))

theorem buscar {k H a : Nat} (p : Lado k a) (u : Atendido k H a)
    (v : ¬BajoEnRed k H a) : ∃ l, Viva k H l ∧ Conecta k H a (9*l+2) := by
  obtain ⟨m,d,i,j,f,t,m1,m2,z⟩ := u.resolve_right v
  have c := acceso (k:=k) ⟨k,Nat.le_refl _,p⟩ ⟨m,by omega,t⟩ m1 m2 z
  obtain ⟨l,g,e,r⟩ := minimo (P:=fun n => Conecta k H a (9*n+2)) (l:=m)
    (c.sumar (izquierdo f t))
  exact ⟨l,⟨by omega,fun w => v (porArista e w),fun n h w => r n h (e.sumar w)⟩,e⟩

theorem retiroPorCorte {k H a b l : Nat} (r : Viva k H l)
    (u : Conecta k H a (9*l+2)) (v : BajoEnRed k H b)
    (e : ∀ K J, k<K → H≤J → Conecta K J a b) : Retiro k H l := by
  refine ⟨r,?_⟩
  intro K J p q t
  have w := Nat.le_of_lt p
  exact t.2.1 (porArista ((ampliar w q u).invertir.sumar (e K J p q)) (conservar w q v))

theorem retiroPorMenor {k H a b l m : Nat} (r : Viva k H l)
    (u : Conecta k H a (9*l+2)) (v : Conecta k H b (9*m+2)) (g : m<l)
    (e : ∀ K J, k<K → H≤J → Conecta K J a b) : Retiro k H l := by
  refine ⟨r,?_⟩
  intro K J p q t
  have w := Nat.le_of_lt p
  exact t.2.2 m g (((ampliar w q u).invertir.sumar (e K J p q)).sumar (ampliar w q v))

theorem asignar {k H : Nat} (f : Falla k H) : ∃ l, Retiro k H l := by
  obtain ⟨x,y,n,d⟩ := f
  have e : ∀ K J, k<K → H≤J → Conecta K J (9*k+2) (81*k+20) := fun _ _ p _ => Conecta.previo p
  have w : ∀ K J, k<K → H≤J → Conecta K J (81*k+20) (9*k+2) :=
    fun K J p q => (e K J p q).invertir
  by_cases u : BajoEnRed k H (9*k+2)
  · obtain ⟨m,s,b⟩ := buscar (Or.inr rfl) y (fun v => d ⟨u,v⟩)
    exact ⟨m,retiroPorCorte s b u w⟩
  obtain ⟨l,r,a⟩ := buscar (Or.inl rfl) x u
  by_cases v : BajoEnRed k H (81*k+20)
  · exact ⟨l,retiroPorCorte r a v e⟩
  obtain ⟨m,s,b⟩ := buscar (Or.inr rfl) y v
  have t : l≠m := by
    intro g
    subst m
    exact n (a.sumar b.invertir)
  by_cases g : m<l
  · exact ⟨l,retiroPorMenor r a b g e⟩
  exact ⟨m,retiroPorMenor s b a (by omega) w⟩

theorem inyeccion (H : Nat → Nat) (mono : ∀ k K, k<K → H k≤H K) :
    ∃ f : Nat → Nat,
      (∀ k, Falla k (H k) → f k<k ∧ k≤12*f k+3 ∧ Aislada (H k) (f k) ∧ Alta k (H k) (f k)) ∧
      ∀ k K, Falla k (H k) → Falla K (H K) → f k=f K → k=K := by
  have p : ∀ k, ∃ l, Falla k (H k) → Retiro k (H k) l := by
    intro k
    by_cases g : Falla k (H k)
    · obtain ⟨l,h⟩ := asignar g
      exact ⟨l,fun _ => h⟩
    exact ⟨0,fun t => False.elim (g t)⟩
  let f (k : Nat) := Classical.choose (p k)
  have r : ∀ k, Falla k (H k) → Retiro k (H k) (f k) := fun k => Classical.choose_spec (p k)
  refine ⟨f,fun k h => origen (r k h).1,?_⟩
  intro k K g h z
  have t := r k g
  have v := r K h
  rw [z] at t
  by_cases b : k<K
  · exact False.elim (t.2 K (H K) b (mono k K b) v.1)
  by_cases c : K<k
  · exact False.elim (v.2 k (H k) c (mono K k c) t.1)
  omega

#print axioms origen
#print axioms asignar
#print axioms inyeccion
end InyeccionRaices
