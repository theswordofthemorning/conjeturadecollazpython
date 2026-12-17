/- Grafo de todos los positivos hasta M. Se permiten P, D, R, V y
   sus inversas sin límite de longitud. T e inversas de T están incluidas. -/
import FlechaUnitaria
namespace TechoTerminal
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal PesoFlechas ListaTerminales

inductive Red (M : Nat) : Nat → Nat → Prop where
  | base {x} : 0<x → x≤M → Red M x x
  | baja {x y} : 0<x → x≤M → Baja x y → Red M x y
  | vuelta {x y} : Red M x y → Red M y x
  | unir {x y z} : Red M x y → Red M y z → Red M x z

def Cerrada (M s : Nat) := ∃ n, Fuente n s ∧ M<24*n+17
def Marca (M s x : Nat) :=
  ∀ m, ∃ i j, m≤i ∧ Avance (· ≤ M) (I x i) (s,j)

variable {M s t x y z k i j : Nat} {p : Punto}

theorem pasoT (g : 0<x) (h : x≤M) (q : T x≤M) : Red M x (T x) := by
  by_cases e : x%2=0
  · exact .baja g h (Or.inl ⟨e,by unfold T; rw [if_pos e]⟩)
  have b : 0<T x := positivo g 1
  exact .vuelta (.baja b q (FechasTerminales.impar (by omega)))

theorem fin (f : Cerrada M s) (h : Avance (· ≤ M) (s,i) p) : (s,i)=p := by
  obtain ⟨n,a,b⟩ := f
  rcases abrir h with e|⟨q,r,_⟩
  · exact e
  cases r with
  | espera => have := (valor a).2; omega
  | real _ u v =>
    have := indice a v
    omega

theorem caracter (f : Cerrada M s) (g : 0<s) : Marca M s s := by
  obtain ⟨n,a,b⟩ := f
  intro m
  refine ⟨m,m,Nat.le_refl _,?_⟩
  rw [(PesoFlechas.fin g a.2 m).1]
  exact .cero

theorem marcaUnica (f : Cerrada M s) (g : 0<s) (h : Marca M t s) : s=t := by
  have p : Terminal s := by obtain ⟨_,a,_⟩ := f; exact a.2
  obtain ⟨i,j,_,u⟩ := h 0
  rw [(PesoFlechas.fin g p i).1] at u
  exact (Prod.mk.inj (fin f u)).1

theorem conserva (f : Cerrada M s)
    (a : ∀ i, Avance (· ≤ M) (I x i) (I y (i+k))) :
    Marca M s x ↔ Marca M s y := by
  constructor
  · intro h m
    obtain ⟨i,j,g,v⟩ := h m
    refine ⟨i+k,j,by omega,?_⟩
    rcases Nat.le_total (I y (i+k)).2 j with l|l
    · exact (recortar (a i) v l).2
    have u := (recortar v (a i) l).2
    rw [← fin f u]
    exact .cero
  intro h m
  obtain ⟨i,j,g,v⟩ := h (m+k)
  obtain ⟨p,e⟩ := Nat.exists_eq_add_of_le (by omega : k≤i)
  rw [e,Nat.add_comm k] at v
  exact ⟨p,j,by omega,.suma (a p) v⟩

theorem bajada (f : Cerrada M s) (g : 0<x) (h : x≤M) (r : Baja x y) :
    Marca M s x ↔ Marca M s y := by
  have c : Cubre (· ≤ M) x := fun _ u => Nat.le_trans (RelojFuente.limite g u) h
  obtain ⟨_,a,b,d⟩ := PesoRamas.reloj g c
  have := (menor g r).2.1
  rcases r with ⟨e,rfl⟩|⟨e,l,v⟩|⟨e,v⟩|⟨e,l,rfl,v⟩
  · exact conserva f (d (by omega) (Or.inl ⟨e,rfl⟩)).1
  · exact conserva f (b _ e l v).1
  · exact conserva f (a _ e v).1
  exact conserva f (d e (Or.inr (Or.inr (Or.inr ⟨e,l,rfl,v⟩)))).1

theorem transporte (f : Cerrada M s) (p : Red M x y) :
    Marca M s x ↔ Marca M s y := by
  induction p with
  | base => exact Iff.rfl
  | baja g h r => exact bajada f g h r
  | vuelta _ ih => exact ih.symm
  | unir _ _ ih ij => exact ih.trans ij

theorem distinta (f : Cerrada M s) (u : Cerrada M t) (p : Red M s t) : s=t := by
  have a : 0<s := by obtain ⟨_,h,_⟩ := f; have := (valor h).2; omega
  have b : 0<t := by obtain ⟨_,h,_⟩ := u; have := (valor h).2; omega
  exact marcaUnica f a ((transporte u p).mpr (caracter u b))

theorem sinUno (f : Cerrada M s) (p : Red M s 1) : False := by
  have a : 0<s := by obtain ⟨_,h,_⟩ := f; have := (valor h).2; omega
  obtain ⟨i,j,_,h⟩ := (transporte f p).mp (caracter f a) 0
  have u : Terminal 1 := by intro b q; unfold Baja at q; omega
  rw [(PesoFlechas.fin (by decide) u i).1] at h
  obtain ⟨_,z,_⟩ := f
  have v : ∀ p q, Avance (· ≤ M) p q → p.1=1 → q.1=1 := by
    intro p q w
    induction w with
    | cero => exact id
    | uno => exact id
    | arco _ _ b =>
      have := (valor b).2
      simp only
      omega
    | suma _ _ ih ij => exact fun e => ij (ih e)
  have r : s=1 := v _ _ h rfl
  have := (valor z).2
  omega

end TechoTerminal
#print axioms TechoTerminal.pasoT
#print axioms TechoTerminal.transporte
#print axioms TechoTerminal.distinta
#print axioms TechoTerminal.sinUno
