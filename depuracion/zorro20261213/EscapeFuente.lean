/- La ausencia de repetición equivale al límite infinito. La misma
   conclusión rige para los valores de un rayo del emparejamiento. -/
import RayoFuente
namespace EscapeFuente
open Salidas EmparejarFuente ClaseFuente FinFuente RayoFuente
variable {x m i j k : Nat} {f : Nat → Nat}

def Escapa (f : Nat → Nat) := ∀ L, ∃ N, ∀ n, N≤n → L<f n

theorem finitos (a : ∀ i j, i<j → f i≠f j) : Escapa f := by
  have evita (L : Nat) : ∃ N, ∀ n, N≤n → f n≠L := by
    by_cases g : ∃ n, f n=L
    · obtain ⟨i,b⟩ := g
      exact ⟨i+1,fun n u v => a i n u (b.trans v.symm)⟩
    exact ⟨0,fun n _ v => g ⟨n,v⟩⟩
  intro L
  induction L with
  | zero =>
    obtain ⟨N,h⟩ := evita 0
    exact ⟨N,fun n u => Nat.pos_of_ne_zero (h n u)⟩
  | succ L ih =>
    obtain ⟨N,h⟩ := evita (L+1)
    obtain ⟨M,t⟩ := ih
    refine ⟨N+M,fun n u => ?_⟩
    have := h n (by omega)
    have := t n (by omega)
    omega

theorem vuelve (a : i<j) (b : iterar i x=iterar j x) (k : Nat) :
    ∃ n, k≤n ∧ iterar n x=iterar i x := by
  induction k with
  | zero => exact ⟨i,by omega,rfl⟩
  | succ k ih =>
    obtain ⟨n,u,t⟩ := ih
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt a)
    rw [sumar] at b
    exact ⟨n+d,by omega,by rw [sumar,t,← b]⟩

theorem ordinaria : Escapa (fun j => iterar j x) ↔ ¬Vuelve x := by
  constructor
  · rintro h ⟨i,j,u,b⟩
    obtain ⟨N,t⟩ := h (iterar i x)
    obtain ⟨n,a,c⟩ := vuelve u b N
    exact Nat.ne_of_lt (t n a) c.symm
  exact fun v => finitos (fun i j a b => v ⟨i,j,a,b⟩)

theorem equivalencia (g : 0<x) (b : Base x m) : Escapa (fun j => iterar j x) ↔
    ∃ f, f 0=m ∧ Rayo f ∧ Escapa f := by
  rw [ordinaria,RayoFuente.equivalencia g b]
  constructor
  · rintro ⟨f,e,t⟩
    exact ⟨f,e,t,finitos t.2⟩
  rintro ⟨f,e,t,_⟩
  exact ⟨f,e,t⟩

end EscapeFuente
#print axioms EscapeFuente.finitos
#print axioms EscapeFuente.ordinaria
#print axioms EscapeFuente.equivalencia
