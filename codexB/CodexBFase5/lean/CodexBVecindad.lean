import CodexBColaEntera

/- Codex B · Cubiertas finitas de puntos y extremos. Se permiten
   preimágenes de más, nunca se omite una preimagen real. -/
namespace CodexBVecindad
open Salidas Finset CodexBColaEntera
variable {D x y i j k J t : ℕ} {S : Finset ℕ}

def paso (S : Finset ℕ) :=
  (S.image (fun z=>2*z)) ∪ S.image (fun z=>(2*z-1)/3)

def antes (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => S ∪ paso (antes S k)

def despues (S : Finset ℕ) (k : ℕ) :=
  (range k).biUnion (fun i=>S.image (iterar i))

theorem al_paso (e : T x ∈ S) : x ∈ paso S := by
  rw [paso,mem_union]
  by_cases p : x%2=0
  · exact Or.inl (mem_image.mpr ⟨_,e,by unfold T;split <;> omega⟩)
  exact Or.inr (mem_image.mpr ⟨_,e,by unfold T;split <;> omega⟩)

theorem anterior (e : iterar i x ∈ S) (l : i<k) : x ∈ antes S k := by
  induction k generalizing i x with
  | zero => omega
  | succ k ih =>
    rw [antes,mem_union]
    cases i with
    | zero => exact Or.inl e
    | succ i => exact Or.inr (al_paso (ih (i:=i) e (by omega)))

theorem posterior (e : x ∈ S) (l : i<k) : iterar i x ∈ despues S k :=
  mem_biUnion.mpr ⟨i,mem_range.mpr l,mem_image.mpr ⟨_,e,rfl⟩⟩

theorem cuenta_paso (S : Finset ℕ) : (paso S).card≤2*S.card := by
  unfold paso
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem cuenta_antes (S : Finset ℕ) (k : ℕ) : (antes S k).card+S.card≤2^k*S.card := by
  induction k with
  | zero => simp [antes]
  | succ k ih =>
    rw [antes,pow_succ',mul_assoc]
    have q := card_union_le S (paso (antes S k))
    have r := cuenta_paso (antes S k)
    omega

theorem cuesta (S : Finset ℕ) (k : ℕ) : (antes S k).card≤2^k*S.card :=
  (Nat.le_add_right _ _).trans (cuenta_antes _ _)

theorem cuenta_despues (S : Finset ℕ) (k : ℕ) : (despues S k).card≤k*S.card := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ range k, S.card := sum_le_sum (fun _ _=>card_image_le)
    _ = _ := by simp

def tardio (D J : ℕ) := ((range (52*J+1)).filter (J≤·)).biUnion (fun i=>altos D 1 i 0)
def final_alto (D J : ℕ) := altos D 1 (52*J) (2*J)
def largo (D J : ℕ) := (altos D (J+1) (78*J) 0).image (iterar (78*J))
def rapido (D J : ℕ) := despues (range (2^(D-2*J))) (78*J)
def fuera (D J : ℕ) := (tardio D J ∪ final_alto D J) ∪ antes (largo D J ∪ rapido D J) J

theorem cuenta_tardio (l : 26*k≤J) (h : 78*J≤D) :
    (tardio D J).card*2^k ≤ (52*J+1)*(4*2^D) := by
  apply le_trans (Nat.mul_le_mul_right _ (card_biUnion_le (s:=(range (52*J+1)).filter (J≤·))
    (t:=fun i=>altos D 1 i 0)))
  rw [sum_mul]
  refine le_trans (sum_le_sum (g:=fun _=>4*2^D) ?_) ?_
  · intro i e
    rw [mem_filter,mem_range] at e
    exact cola (t:=2*k) (by omega) (by omega) (by omega)
  rw [sum_const_nat (m:=4*2^D) (fun _ _=>rfl)]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp))

theorem cuenta_final (l : 26*k≤J) (h : 78*J≤D) :
    (final_alto D J).card*2^k≤4*2^D :=
  cola (t:=4*J) (by omega) (by omega) (by omega)

theorem cuenta_largo (l : 26*k≤J) (h : 78*J≤D) :
    2^J*(largo D J).card*2^k≤4*2^D := by
  rw [mul_comm (2^J),mul_assoc,←pow_add]
  exact (Nat.mul_le_mul_right _ card_image_le).trans
    (cola (t:=6*J) (by omega) (by omega) (by omega))

theorem cuenta_rapido (l : 26*k≤J) (h : 78*J≤D) :
    2^J*(rapido D J).card*2^k≤78*J*2^D := by
  have g := cuenta_despues (range (2^(D-2*J))) (78*J)
  rw [card_range] at g
  calc
    _ ≤ 2^J*(78*J*2^(D-2*J))*2^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g)
    _ = 78*J*2^(J+(D-2*J)+k) := by rw [pow_add,pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem cuenta (l : 26*k≤J) (h : 78*J≤D) :
    (fuera D J).card*2^k≤(286*J+12)*2^D := by
  let s := tardio D J
  let t := final_alto D J
  let a := largo D J
  let c := rapido D J
  have aux : (fuera D J).card≤s.card+t.card+2^J*(a.card+c.card) :=
    (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _)
      ((cuesta _ _).trans (Nat.mul_le_mul_left _ (card_union_le _ _))))
  calc
    _ ≤ (s.card+t.card+2^J*(a.card+c.card))*2^k := Nat.mul_le_mul_right _ aux
    _ = (s.card*2^k+t.card*2^k)+(2^J*a.card*2^k+2^J*c.card*2^k) := by ring
    _ ≤ ((52*J+1)*(4*2^D)+4*2^D)+(4*2^D+78*J*2^D) :=
      Nat.add_le_add (Nat.add_le_add (cuenta_tardio l h) (cuenta_final l h))
        (Nat.add_le_add (cuenta_largo l h) (cuenta_rapido l h))
    _ = _ := by ring

end CodexBVecindad

#print axioms CodexBVecindad.anterior
#print axioms CodexBVecindad.cuenta_antes
#print axioms CodexBVecindad.cuenta_despues
#print axioms CodexBVecindad.cuenta
