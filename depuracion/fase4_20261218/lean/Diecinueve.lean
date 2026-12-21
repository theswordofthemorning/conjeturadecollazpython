import FechaSocio

/- Umbral exacto del desfase en la familia 3^19 | x, 2^H | x+1.
   Se optimiza sobre la familia. El menor puede depender del origen. -/
namespace ImparesSocio
open Salidas Reinicios
variable {H B P L l d r s : ℕ}

def acepta (B L r : ℕ) (varia : Bool) : Bool :=
  let s := peso L r - B
  let H := if varia then 4*s else 1
  let M := 3^s-iterar L r
  decide (0 < r ∧ 0 < s ∧ peso L r = B+s ∧ iterar L r < 3^s ∧
    PuenteFases.referencia H M = 1 ∧ PuenteFases.peso H M + s = H)

theorem verifica (q : Bool) :
    acepta B L r q=true ↔ ∃ s, Centro B (if q then 4*s else 1) L r s := by
  constructor
  · intro h
    refine ⟨peso L r-B,?_⟩
    unfold Centro
    exact of_decide_eq_true h
  · rintro ⟨s,a,b,c,d,e,f⟩
    unfold acepta
    dsimp only
    rw [show peso L r-B=s by omega]
    exact decide_eq_true ⟨a,b,c,d,e,f⟩

def sinCentro (B l : ℕ) (q : Bool) :=
  (List.range l).all fun L =>
    (List.range (2^L/3^B+1)).all (fun r => !acepta B L r q)

theorem sinCentro_ok (q : Bool) (h : sinCentro B l q = true)
    (c : Centro B (if q then 4*s else 1) L r s) : l≤L := by
  have a := acotado c
  have b : r≤2^L/3^B := (Nat.le_div_iff_mul_le (by positivity)).mpr a.le
  by_contra! n
  have e := List.all_eq_true.mp (List.all_eq_true.mp h L (List.mem_range.mpr n))
    r (List.mem_range.mpr (by omega))
  have g := (verifica (B:=B) (L:=L) (r:=r) q).mpr ⟨s,c⟩
  simp [g] at e

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem tabla : sinCentro 19 39 true && sinCentro 19 40 false := by decide +kernel

theorem presupuesto (h : l ≤ L) (e : L ≤ P)
    (g : 2^P < 3^(B+(P-L))) (a : 3^(B+d) ≤ 2^(l+d)) : l+d < P := by
  by_contra! n
  have b : P-L≤d := by omega
  let k := d-(P-L)
  have u : 2^P*2^k < 3^(B+(P-L))*3^k :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) k))
      (Nat.mul_lt_mul_of_pos_right g (by positivity))
  rw [←pow_add,←pow_add,show B+(P-L)+k=B+d by unfold k;omega] at u
  exact u.not_ge (a.trans (Nat.pow_le_pow_right (by decide) (by unfold k;omega)))

theorem prolongar (h : Centro B H L r s) (g : 2^d < 3^(B+(d-L)))
    (e : L≤d) (a : d≤P) : Posible B H P := by
  refine ⟨L,r,s,h,by omega,?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [pow_add,show B+(d+k-L)=B+(d-L)+k by omega,pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) k))
    (Nat.mul_lt_mul_of_pos_right g (by positivity))

theorem desplaza (c : Centro B H L r s) {J : ℕ} (e : H≤J) :
    Centro B J L r s := by
  obtain ⟨a,b,d,f,g⟩ := c
  exact ⟨a,b,d,f,alargar g e⟩

theorem primera : Posible 19 1 P ↔ 57 ≤ P := by
  constructor
  · rintro ⟨L,r,s,c,h,g⟩
    have lo := sinCentro_ok (s:=s) false (Bool.and_eq_true_iff.mp tabla).2 c
    exact presupuesto (d:=16) lo h g (by decide)
  · intro h
    have c : Centro 19 1 40 1 1 := by unfold Centro;decide +kernel
    exact prolongar c (d:=57) (by decide) (by decide) h

theorem siguientes (hH : 2≤H) : Posible 19 H P ↔ 55 ≤ P := by
  constructor
  · rintro ⟨L,r,s,c,h,g⟩
    have lo := sinCentro_ok (s:=s) true (Bool.and_eq_true_iff.mp tabla).1 (reducir c)
    exact presupuesto (d:=15) lo h g (by decide)
  · intro h
    have c : Centro 19 2 39 251 2 := by unfold Centro;decide +kernel
    exact prolongar (desplaza c hH) (d:=55) (by decide) (by decide) h

theorem diecinueve (hH : 0<H) :
    (∃ x m, Encuentro 19 H P x m) ↔ (if H=1 then 57 else 55) ≤ P := by
  rw [caracterizacion (by decide)]
  split
  · next e => subst H; exact primera
  · exact siguientes (by omega)

end ImparesSocio
#print axioms ImparesSocio.tabla
#print axioms ImparesSocio.diecinueve
