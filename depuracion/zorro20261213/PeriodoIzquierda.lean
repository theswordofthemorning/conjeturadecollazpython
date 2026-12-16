/- Cada resto binario admite ocho levantamientos distintos en el periodo. -/
import RestosIzquierda
namespace PeriodoIzquierda
open CribaIzquierda ExactaIzquierda

def opciones (s : Nat) := (List.range 9).filter (fun j => (s+2^20*j)%9!=2)
def bloque (r : Nat) := (opciones (r%9)).map (fun j => r+2^20*j)
def codigos := restos.flatMap bloque

theorem ocho (r : Nat) : (bloque r).length=8 := by
  rw [bloque,List.length_map]
  have h : ∀ s ∈ List.range 9, (opciones s).length=8 := by decide +kernel
  exact h _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))

theorem tamano (L : List Nat) : (L.flatMap bloque).length=8*L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ocho,ih,List.length_cons]
    omega

theorem uno {r k : Nat} (p : r<2^20) :
    k ∈ bloque r ↔ k<9*2^20 ∧ k%2^20=r ∧ k%9≠2 := by
  simp only [bloque,opciones,List.mem_map,List.mem_filter,List.mem_range,bne_iff_ne]
  constructor
  · rintro ⟨j,⟨g,h⟩,rfl⟩
    rw [Nat.mod_add_mod] at h
    exact ⟨by omega,by omega,h⟩
  rintro ⟨g,h,t⟩
  refine ⟨k/2^20,⟨by omega,?_⟩,by omega⟩
  rw [Nat.mod_add_mod]
  omega

theorem sinDuplicados {L : List Nat} (a : L.Nodup) (g : ∀ r ∈ L, r<2^20) :
    (L.flatMap bloque).Nodup := by
  induction L with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨b,c⟩ := List.nodup_cons.mp a
    have f := g r (by simp)
    have t : ∀ s ∈ rs, s<2^20 := fun s w => g s (List.mem_cons_of_mem _ w)
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih c t,?_⟩
    · unfold bloque opciones List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.filter
      exact List.Pairwise.imp (fun x => by omega) (List.nodup_range (n:=9))
    intro k p m q e
    subst m
    obtain ⟨s,u,v⟩ := List.mem_flatMap.mp q
    have w := ((uno f).mp p).2.1
    have y := ((uno (t _ u)).mp v).2.1
    exact b ((show s=r by omega) ▸ u)

theorem todos {L : List Nat} (g : ∀ r ∈ L, r<2^20) (k : Nat) :
    k%9437184 ∈ L.flatMap bloque ↔ k%9≠2 ∧ k%2^20 ∈ L := by
  constructor
  · intro q
    obtain ⟨s,u,v⟩ := List.mem_flatMap.mp q
    obtain ⟨_,w,y⟩ := (uno (g s u)).mp v
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^20 ∣ 9437184)] at w
    rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 9437184)] at y
    exact ⟨y,by rw [w]; exact u⟩
  rintro ⟨a,h⟩
  exact List.mem_flatMap.mpr ⟨_,h,(uno (g _ h)).mpr
    ⟨Nat.mod_lt _ (by decide),Nat.mod_mod_of_dvd _ (by decide),
      by rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 9437184)]; exact a⟩⟩

theorem periodo : codigos.Nodup ∧ codigos.length=43080 ∧
    ∀ k, 0<k → (¬Visita k 20 ↔ k%9437184 ∈ codigos) := by
  have g : ∀ r ∈ restos, r<2^20 := fun r t => ((inventario.2.2 r).mp t).1
  have l : 8*restos.length=43080 := congrArg (fun j => 8*j) inventario.2.1
  exact ⟨sinDuplicados inventario.1 g,(tamano restos).trans l,
    fun k p => (caracterizacion p).trans (todos g k).symm⟩

#print axioms ocho
#print axioms periodo
end PeriodoIzquierda
