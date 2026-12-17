/- Extender una enumeración inyectiva cerrada bajo T dentro del
   intervalo. Sólo se agrega el tramo anterior al primer encuentro. -/
import CantidadAditiva
namespace UnirTramos
open Salidas TiempoTecho
variable {f : Nat → Nat} {k N x i n : Nat}

def En (f : Nat → Nat) (k x : Nat) := ∃ i, i<k ∧ f i=x
def Nuevo (N : Nat) (f : Nat → Nat) (k x i : Nat) :=
  iterar i x<N ∧ ¬En f k (iterar i x) ∧ ∀ j, j<i → iterar j x≠iterar i x

structure Lista (N : Nat) (f : Nat → Nat) (k : Nat) : Prop where
  acotada : ∀ i, i<k → f i<N
  unica : ∀ i j, i<j → j<k → f i≠f j
  sigue : ∀ y, En f k y → T y<N → En f k (T y)

def pegar (f : Nat → Nat) (k x j : Nat) :=
  if j<k then f j else iterar (j-k) x

theorem primero (N : Nat) (f : Nat → Nat) (k x : Nat) :
    ∃ n, ¬Nuevo N f k x n ∧ ∀ i, i<n → Nuevo N f k x i := by
  have b : ∃ i, ¬Nuevo N f k x i := by
    apply Classical.byContradiction
    intro z
    have p (i : Nat) : Nuevo N f k x i := Classical.byContradiction fun v => z ⟨i,v⟩
    have := Franjas.palomar (m:=N+1) (n:=N) (fun i => iterar i x)
      (fun i _ => (p i).1) (fun i j t _ => (p j).2.2 i t)
    omega
  obtain ⟨i,q⟩ := b
  obtain ⟨n,t,u⟩ := OctavaDoble.primero (P:=fun i => ¬Nuevo N f k x i) q
  exact ⟨n,t,fun j e => Classical.byContradiction (u j e)⟩

theorem anterior (a : En f k i) (n x : Nat) : En (pegar f k x) (k+n) i := by
  obtain ⟨j,b,rfl⟩ := a
  exact ⟨j,by omega,by rw [pegar,if_pos b]⟩

theorem incluye (p : ¬Nuevo N f k x n) (t : i≤n) (b : iterar i x<N) :
    En (pegar f k x) (k+n) (iterar i x) := by
  have a (j : Nat) (u : j<n) : En (pegar f k x) (k+n) (iterar j x) :=
    ⟨k+j,by omega,by rw [pegar,if_neg (by omega : ¬k+j<k),Nat.add_sub_cancel_left]⟩
  by_cases e : i<n
  · exact a _ e
  have eq : i=n := by omega
  subst i
  apply Classical.byContradiction
  intro z
  exact p ⟨b,fun h => z (anterior h n x),fun j u v => z (v ▸ a j u)⟩

theorem extender (a : Lista N f k) (p : ¬Nuevo N f k x n)
    (u : ∀ i, i<n → Nuevo N f k x i) : Lista N (pegar f k x) (k+n) := by
  constructor
  · intro i v
    rw [pegar]
    split
    · exact a.acotada i (by omega)
    exact (u (i-k) (by omega)).1
  · intro i j b d
    rw [pegar,pegar]
    split <;> split
    · exact a.unica i j b (by omega)
    · exact fun h => (u (j-k) (by omega)).2.1 ⟨i,by omega,h⟩
    · omega
    exact (u (j-k) (by omega)).2.2 (i-k) (by omega)
  rintro y ⟨i,v,rfl⟩ w
  rw [pegar] at w ⊢
  split at w
  · rename_i t
    rw [if_pos t]
    exact anterior (a.sigue _ ⟨i,t,rfl⟩ w) n x
  rename_i t
  rw [if_neg t]
  have e : iterar (i-k+1) x=T (iterar (i-k) x) := by rw [sumar]; rfl
  rw [← e] at w ⊢
  exact incluye p (by omega) w

theorem coste (d : Nat → Nat) (f : Nat → Nat) (k x n : Nat) :
    suma (fun i => d (pegar f k x i)) (k+n)=
      suma (fun i => d (f i)) k+suma (fun i => d (iterar i x)) n := by
  rw [CapasPrefijos.partir]
  congr 1
  · apply Nat.le_antisymm <;> apply SumaParidades.comparar <;>
      intro i u <;> rw [pegar,if_pos u] <;> exact Nat.le_refl _
  have b (i : Nat) : pegar f k x (k+i)=iterar i x := by
    rw [pegar,if_neg (by omega : ¬k+i<k),Nat.add_sub_cancel_left]
  simp only [b]

end UnirTramos
#print axioms UnirTramos.primero
#print axioms UnirTramos.extender
#print axioms UnirTramos.coste
