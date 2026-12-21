import Subfamilias

/- En un mismo padre, prolongar con ceros significa mantener exactamente
   el mismo t. La criba es la de Letras, con estado terminal libre. -/
namespace ColaCeros
open Salidas Reinicios Letras Raices IgualdadIdentitaria Cota

variable {x r t k j : ℕ}

theorem abreviado (k x : ℕ) :
    ∃ i, iterar i x = camino k x ∨ 2*iterar i x = camino k x := by
  induction k with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨i, h|h⟩ := ih
    · refine ⟨i+1, ?_⟩
      rw [Salidas.sumar,camino_mas_uno,←h]
      simp only [iterar,T,IgualdadIdentitaria.paso]
      split <;> omega
    · refine ⟨i,Or.inl ?_⟩
      rw [camino_mas_uno,←h,paso_par (by omega)]
      omega

theorem bucle (d : ℕ) : peso (2*d) 1 = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.mul_succ, Nat.add_comm _ 2, sumaPeso,
        show iterar 2 1 = 1 by rfl, show peso 2 1 = 1 by rfl, ih, Nat.add_comm]

theorem cota_ficha {f : Ficha} (hc : ciclo r t k = some f) :
    f.w = peso (16+k) (inicio r t) ∧ umbral (16+k) ≤ f.w+11 := by
  induction k generalizing f with
  | zero =>
    simp only [ciclo,Option.some.injEq] at hc
    subst f
    exact ⟨(prefijo r t).2.symm, by unfold umbral; omega⟩
  | succ k ih =>
    rw [ciclo] at hc
    cases eq : ciclo r t k with
    | none => simp [eq] at hc
    | some g =>
      obtain ⟨hw,hg⟩ := ih eq
      rw [eq,Option.bind_some] at hc
      have ev : peso (16+(k+1)) (inicio r t) = g.w + (letra r t k).toNat := by
        rw [← Nat.add_assoc,sumaPeso,hw,letra,paridad]
        simp [peso]
      have hs := (salto_umbral (16+k)).2
      unfold Letras.paso at hc
      split at hc
      · contradiction
      · rename_i hn
        injection hc with e
        subst f
        refine ⟨ev.symm,?_⟩
        change umbral (16+k+1) ≤ g.w + (letra r t k).toNat+11
        cases u : letra r t k <;> simp [u] at hn ⊢ <;> omega

theorem cae (hl : LlegaA1 (inicio r t)) : ∃ k, ciclo r t k = none := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨i,hi⟩ := abreviado a (inicio r t)
  rw [ha] at hi
  have he : iterar i (inicio r t) = 1 := by omega
  let d := 2*i+60
  let k := i+2*d-16
  have e : 16+k=i+2*d := by unfold k d; omega
  refine ⟨k, ?_⟩
  cases h : ciclo r t k with
  | none => rfl
  | some f =>
    obtain ⟨hw,hl⟩ := cota_ficha h
    rw [hw,e,sumaPeso,he,bucle] at hl
    have := Cota.tope i (inicio r t)
    unfold umbral d at hl
    omega

theorem persiste (h : ciclo r t k = none) (e : k ≤ j) : ciclo r t j = none := by
  induction j, e using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [ciclo,ih]; rfl

theorem familia (h : ciclo r t k = none) (hr : 1 < r) (q : ℕ) :
    Precio.Baja (inicio r (t+2^k*q)) := by
  have hq : 1 < inicio r (t+2^k*q) := by unfold inicio; omega
  by_contra he
  obtain ⟨f,e,_⟩ := requerido hq ((sin_socio (by omega)).mpr he) k
  have p : ciclo r (t+2^k*q) k = none := by
    rw [←sobra, Nat.add_mul_mod_self_left, sobra, h]
  rw [p] at e
  contradiction

/-- B es una cota del parámetro. K es la cantidad de bits leídos tras el padre. -/
def Vacia (B K : ℕ) : Prop :=
  ∀ r ∈ padres, ∀ t < B, ciclo r t K = none

theorem umbral_finito (h : Collatz) (B : ℕ) : ∃ K, Vacia B K := by
  let s := padres ×ˢ Finset.range B
  have aux (z : ℕ × ℕ) (hz : z ∈ s) : ∃ k, ciclo z.1 z.2 k = none := by
    have hr := (en_rango (Finset.mem_product.mp hz).1).1
    exact cae (h _ (by unfold inicio; omega))
  choose! f hf using aux
  obtain ⟨K,hK⟩ := (s.image f).exists_le
  refine ⟨K,fun r hr t ht => ?_⟩
  have hz : (r,t) ∈ s := Finset.mem_product.mpr ⟨hr,Finset.mem_range.mpr ht⟩
  exact persiste (hf _ hz) (hK _ (Finset.mem_image_of_mem _ hz))

theorem por_ceros (h : ∀ B, ∃ K, Vacia B K) : Collatz := by
  intro x hx
  obtain ⟨m,hm,e,_⟩ := Raices.existe hx
  have un : m=1 := by
    have := hm.1
    by_contra! hn
    have hh : 1 < m := by omega
    have hr := esta (Raices.obligado hm hh).2
    obtain ⟨K,hK⟩ := h (m/MF+1)
    have c := hK _ hr (m/MF) (by omega)
    have im : inicio (m%MF) (m/MF) = m := Nat.mod_add_div m MF
    obtain ⟨_,d,_⟩ := requerido (r:=m%MF) (t:=m/MF)
      (by rwa [im]) (by rwa [im]) K
    rw [c] at d
    contradiction
  exact (llega_a_1_iff x).mpr (by rwa [un] at e)

theorem criterio : Collatz ↔ ∀ B, ∃ K, Vacia B K := ⟨umbral_finito,por_ceros⟩

#print axioms cae
#print axioms familia
#print axioms criterio
end ColaCeros
