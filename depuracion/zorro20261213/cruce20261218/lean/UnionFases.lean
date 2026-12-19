import TasaCruces

/-!
  Unión de las n preguntas que comienzan en las posiciones 0,…,n−1.
  Cuando se agrega la posición 0 se descuenta sólo el primer acierto
  posterior. Esto sigue siendo exacto para cualquier número de solapes.
-/
namespace Baile.Solape
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}
open PuenteFases (F referencia)
variable {u v z h l : ℕ}

def toca (d n x : ℕ) := ∃ i, i<n ∧ copia d (iterar i x)

theorem sucesiva : toca d (n+1) x ↔ copia d x ∨ toca d n (T x) := by
  constructor
  · rintro ⟨_|i,hi,h⟩
    · left;exact h
    · exact Or.inr ⟨i,by omega,h⟩
  rintro (h|⟨i,hi,h⟩)
  · exact ⟨0,by omega,h⟩
  exact ⟨i+1,by omega,h⟩

theorem siguiente : copia d x ∧ toca d n (T x) ↔
    ∃ i∈range n, proxima d (i+1) x := by
  constructor
  · rintro ⟨hx,j,hj,he⟩
    have h : ∃ i, copia d (iterar i (T x)) := ⟨j,he⟩
    refine ⟨Nat.find h, mem_range.mpr (lt_of_le_of_lt (Nat.find_min' h he) hj),
      hx,Nat.find_spec h,?_⟩
    rintro (_|i) hi hj'
    · omega
    exact Nat.find_min h (show i<Nat.find h by omega)
  rintro ⟨i,hi,ha,hb,_⟩
  exact ⟨ha,i,mem_range.mp hi,hb⟩

theorem unica (hp : proxima d (i+1) x) (hq : proxima d (j+1) x) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hq.2.2 (i+1) (by omega) (by omega) hp.2.1).elim
  · exact h
  exact (hp.2.2 (j+1) (by omega) (by omega) hq.2.1).elim

theorem balance (d n x : ℕ) :
    marca (toca d (n+1)) x = marca (toca d n) (T x) + marca (copia d) x -
      ∑ i∈range n, marca (proxima d (i+1)) x := by
  have he : marca (fun y => copia d y ∧ toca d n (T y)) x =
      ∑ i∈range n, marca (proxima d (i+1)) x :=
    suma_marca (P:=fun i => proxima d (i+1)) siguiente (fun _ _ _ _ => unica)
  rw [←he]
  by_cases h : copia d x <;> by_cases g : toca d n (T x) <;> simp [marca,sucesiva,h,g]

theorem locales (d : ℕ) : Local d (marca (copia d)) :=
  fun n x => if_congr (repite d n x) rfl rfl

theorem posicion (hi : i+d≤k) (n x : ℕ) :
    copia d (iterar i (2^k*n+x)) ↔ copia d (iterar i x) := by
  have he := (((locales d).lee i).alarga hi) n x
  by_contra h
  by_cases a : copia d (iterar i (2^k*n+x)) <;>
    by_cases b : copia d (iterar i x) <;> simp_all [marca]

theorem toca_local (d n : ℕ) (k : ℕ) (hk : ∀ i<n, i+d≤k) :
    ∀ l x, toca d n (2^k*l+x) ↔ toca d n x := by
  intro l x
  exact exists_congr (fun i => and_congr_right (fun hi => posicion (hk i hi) l x))

theorem proxima_local (d j : ℕ) : Local (j+d) (marca (proxima d j)) := by
  intro n x
  refine if_congr ?_ rfl rfl
  unfold proxima
  have he : copia d (2^(j+d)*n+x) ↔ copia d x := posicion (i:=0) (by omega) n x
  rw [he,posicion (show j+d≤j+d from le_rfl) n x]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  exact forall_congr' (fun i => forall_congr' (fun _ => forall_congr' (fun _ =>
    not_congr (posicion (by omega) n x))))

#print axioms sucesiva
#print axioms siguiente
#print axioms unica
#print axioms balance
#print axioms locales
#print axioms posicion
#print axioms toca_local
#print axioms proxima_local
end
end Baile.Solape
