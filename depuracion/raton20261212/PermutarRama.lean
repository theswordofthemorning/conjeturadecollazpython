/- Distribución exacta de un período de índices de R. -/
import PlazoRama

namespace PlazoRama
open Salidas SieteRelojes PodaM

theorem permutar {l s : List Nat} (hu : l.Nodup) (hs : l ⊆ s) (hl : l.length=s.length) :
    l.Perm s := by
  induction l generalizing s with
  | nil => cases s <;> simp_all
  | cons a l ih =>
    rw [List.nodup_cons] at hu
    have ha : a ∈ s := hs (by simp)
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨ha,ih hu.2 ?_ ?_⟩
    · intro b hb
      have hne : b≠a := by rintro rfl; exact hu.1 hb
      exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons_of_mem _ hb))
    rw [List.length_erase_of_mem ha,←hl,List.length_cons]
    omega

theorem permutar_rango {n : Nat} (f : Nat → Nat) (hr : ∀ i, i<n → f i<n)
    (hi : ∀ i j, i<n → j<n → f i=f j → i=j) :
    ((List.range n).map f).Perm (List.range n) := by
  apply permutar
  · unfold List.Nodup
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {i j} h1 h2 he hf =>
      he (hi i j (List.mem_range.mp h1) (List.mem_range.mp h2) hf)) List.nodup_range
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hr i (List.mem_range.mp hi))
  simp

theorem paridad (w n : Nat) : destino w n%2=w%2 := by
  induction n with
  | zero => have := escala w 0; simp at this; omega
  | succ n ih => rw [siguiente]; omega

theorem recomponer (m u : Nat) :
    u%2^(m+1)=2*(u/2%2^m)+u%2 := by
  have h1 := Nat.mod_mul_right_div_self u 2 (2^m)
  have h2 := Nat.mod_mul_right_mod u 2 (2^m)
  rw [Nat.pow_succ']
  omega

def casilla (w n m i : Nat) := destino w (n+i)/2%2^m

theorem igual_resto {x y m : Nat} (he : x%2^(m+1)=y%2^(m+1)) :
    (4*x+1)%2^(m+3)=(4*y+1)%2^(m+3) := by
  rw [show 2^(m+3)=4*2^(m+1) by rw [show m+3=2+(m+1) by omega,Nat.pow_add]]
  rw [Nat.add_mod,Nat.add_mod (4*y),Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,he]

theorem unica (w n m : Nat) (i j : Nat) (hi : i<2^m) (hj : j<2^m)
    (hf : casilla w n m i=casilla w n m j) : i=j := by
  unfold casilla at hf
  have he : destino w (n+i)%2^(m+1)=destino w (n+j)%2^(m+1) := by
    rw [recomponer,recomponer m (destino w (n+j)),hf,paridad,paridad]
  have hh := igual_resto he
  rw [escala,escala,Nat.add_comm n i,Nat.add_comm n j,Nat.pow_add 9 i,Nat.pow_add 9 j,
      Nat.mul_assoc,Nat.mul_assoc] at hh
  have ht : 9^n*(4*w+1)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod]; simp; omega
  exact Retiro.unicos ht hi hj hh

theorem permutacion (w n m : Nat) :
    ((List.range (2^m)).map (casilla w n m)).Perm (List.range (2^m)) :=
  permutar_rango _ (fun _ _ => Nat.mod_lt _ (Nat.pow_pos (by decide))) (unica w n m)

theorem afin (x d : Nat) : destino x d=destino 0 d+3^(2*d)*x := by
  have he := escala x d
  rw [Nat.mul_add,Nat.mul_left_comm _ 4,Nat.mul_one] at he
  have hz := escala 0 d
  simp at hz
  rw [Nat.pow_mul]
  change destino x d=destino 0 d+9^d*x
  omega

theorem exito_resto {m x y : Nat} (d : Nat) (he : x%2^(m+1)=y%2^(m+1)) :
    Exito m d x ↔ Exito m d y := by
  have hg (u : Nat) : Exito m d u ↔
      u%2^(m+1) ∈ candidatos (m+1) 0 (2*d) 0 (destino 0 d) := by
    rw [Exito,afin,← lista,Nat.pow_zero,Nat.one_mul,Nat.zero_add]
  rw [hg,hg,he]

theorem indice (w n m i d : Nat) :
    Exito m d (destino w (n+i)) ↔ Exito m d (2*casilla w n m i+w%2) := by
  apply exito_resto
  have hu : 2*casilla w n m i+w%2<2^(m+1) := by
    have ht : casilla w n m i<2^m := Nat.mod_lt _ (Nat.pow_pos (by decide))
    rw [Nat.pow_succ']
    omega
  rw [Nat.mod_eq_of_lt hu,recomponer,paridad]
  rfl

#print axioms permutacion
#print axioms indice
end PlazoRama
