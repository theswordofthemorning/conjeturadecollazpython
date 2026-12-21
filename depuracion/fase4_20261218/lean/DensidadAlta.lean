import Terminal

/-!
  Frecuencias en los primeros N parámetros naturales. La cota N₀ puede
  depender de la tolerancia. El tiempo de espera también puede depender
  de ella, pero será común para las terminaciones seleccionadas.
-/
namespace TablaAlta
open Finset
open scoped Classical

noncomputable def cuenta (P : ℕ → Prop) (N : ℕ) := ((range N).filter P).card

def Densidad (P : ℕ → Prop) (m d : ℕ) : Prop :=
  ∀ u : ℕ, 0<u → ∃ N₀ : ℕ, ∀ N, N₀≤N → u*m*N ≤ d*(u*cuenta P N + N)

variable {a b s n y k u q m d J L N Z : ℕ} {P : ℕ → Prop}
  {S : Finset ℕ} {r : Bool}

theorem bloques (hq : 0<q) (hi : ∀ i∈S, i<q)
    (h : ∀ i∈S, ∀ j : ℕ, J≤j → P (i+q*j)) (hl : L=N/q-J) :
    S.card*L ≤ cuenta P N := by
  rw [← card_range L,←card_product]
  apply card_le_card_of_injOn (fun p => p.1+q*(J+p.2))
  · intro p hp
    obtain ⟨hp1,hp2⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_range.mpr ?_,h p.1 hp1 _ (by omega)⟩
    change p.1 + q * (J+p.2) < N
    have hp3 := mem_range.mp hp2
    have hb := Nat.mul_le_mul_left q (show J+p.2+1≤N/q by omega)
    rw [mul_add q (J+p.2),mul_one] at hb
    have := hi p.1 hp1
    have := Nat.div_add_mod N q
    omega
  · intro p hp v hv he
    have hp1 := hi p.1 (mem_product.mp hp).1
    have hv1 := hi v.1 (mem_product.mp hv).1
    dsimp at he
    have g := congrArg (fun t => t%q) he
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hp1,Nat.mod_eq_of_lt hv1] at g
    rw [g] at he
    have eq := Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
    exact Prod.ext g (Nat.add_left_cancel eq)

theorem colaComun (h : ∀ i∈S, ∃ j₀ : ℕ, ∀ j, j₀≤j → P (i+q*j)) :
    ∃ J : ℕ, ∀ i∈S, ∀ j, J≤j → P (i+q*j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨b,hb⟩ := h a (mem_insert_self a S)
    obtain ⟨c,hc⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    refine ⟨max b c,?_⟩
    intro i hi j hj
    rcases mem_insert.mp hi with rfl|g
    · exact hb j (by omega)
    · exact hc i g j (by omega)

theorem bordes (hq : 0<q) (h : ∀ i∈S, i<q ∧ ∃ j₀ : ℕ, ∀ j, j₀≤j → P (i+q*j)) :
    ∃ Z, ∀ N : ℕ, S.card*N ≤ q*(cuenta P N+Z) := by
  obtain ⟨J,hJ⟩ := colaComun (fun i hi => (h i hi).2)
  refine ⟨S.card*(J+1),?_⟩
  intro N
  let L := N/q-J
  have hc := bloques (N:=N) (L:=L) hq (fun i hi => (h i hi).1) hJ rfl
  have hn : N ≤ q*(L+(J+1)) := by
    have hh := Nat.mul_le_mul_left q (show N/q+1≤L+(J+1) by unfold L;omega)
    rw [mul_add q (N/q),mul_one] at hh
    have := Nat.div_add_mod N q
    have := Nat.mod_lt N hq
    omega
  calc
    _ ≤ S.card*(q*(L+(J+1))) := Nat.mul_le_mul_left _ hn
    _ = q*(S.card*L+S.card*(J+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem promueve (hs : ∀ v : ℕ, 0<v → ∃ (q : ℕ) (S : Finset ℕ), 0<q ∧
    (∀ i∈S, i<q ∧ ∃ j₀ : ℕ, ∀ j, j₀≤j → P (i+q*j)) ∧
    v*m*q ≤ d*(v*S.card+q)) : Densidad P m d := by
  intro u hu
  obtain ⟨q,S,hq,hS,hm⟩ := hs (2*u) (by omega)
  obtain ⟨Z,hZ⟩ := bordes hq hS
  refine ⟨2*u*Z,?_⟩
  intro N hN
  have hp : 2*u*S.card*N ≤ q*(2*u*cuenta P N+N) := by
    calc
      _ = 2*u*(S.card*N) := by ring
      _ ≤ 2*u*(q*(cuenta P N+Z)) := Nat.mul_le_mul_left _ (hZ N)
      _ = q*(2*u*cuenta P N + 2*u*Z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*q by omega)
  calc
    _ = 2*u*m*q*N := by ring
    _ ≤ d*(2*u*S.card+q)*N := Nat.mul_le_mul_right N hm
    _ = d*(2*u*S.card*N+q*N) := by ring
    _ ≤ d*(q*(2*u*cuenta P N+N)+q*N) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

def Logro (a b n y s t : ℕ) : Prop :=
  TrasCorte.Signo (y+a*t) s ∧ ∃ k, Uno (n+b*t) (y+a*t) k

theorem densidad (n : ℕ) (h : valida a b s r)
    (ha : a%3=0) (ho : a%2=1) (hb : b%2=0) (hr : y%3=resto r) :
    Densidad (Logro a b n y s) (saldo a b s r) 928 := by
  apply promueve
  intro v _
  let k := 15*v^2*a
  obtain ⟨S,hS,hc⟩ := clases k a b n y s r h ha ho hb hr
  refine ⟨2^k,S,Nat.pow_pos (by decide),?_,?_⟩
  · intro i hi
    obtain ⟨⟨hp,J,hJ⟩,hs⟩ := hc i hi
    exact ⟨hp,J,fun j hj => ⟨hs j,k,hJ j hj⟩⟩
  · calc
      _ = v*(saldo a b s r*2^k) := by ring
      _ ≤ v*(928*(elegidas k a b s r+altas k a b)) := Nat.mul_le_mul_left _ (cuentaSigno k h)
      _ = 928*(v*elegidas k a b s r+v*altas k a b) := by ring
      _ ≤ _ := by
        rw [hS]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (suficiente h.2.1 (le_refl k)) _)

#print axioms promueve
#print axioms densidad
end TablaAlta
