/- Desde una fase acotada se recorren los múltiplos del giro en las
   dos direcciones. En a tramos separados, alguno consume a lo sumo s/a. -/
import VentanasGiro
namespace Camaleonas
open Salidas Finset
variable {n x y h a L b R : ℕ}

theorem razon_bits (hr : Rotacion n x y) (hR : 3^(desacuerdos n x y/2)≤2^R)
    (hx : x<2^b) : y<2^(b+R) := by
  have hh := Nat.le_trans (cociente_rotacion hr) (Nat.mul_le_mul hR (show x+1≤2^b from hx))
  rw [mul_comm (2^R),←pow_add] at hh
  exact hh

theorem cadena_bits (hr : Rotacion n x y) (hh : iterar h x=y)
    (hR : 3^(desacuerdos n x y/2)≤2^R) (i k : ℕ) (B : ℕ) :
    (iterar (i*h) x<2^B → iterar ((i+k)*h) x<2^(B+k*R)) ∧
    (iterar ((i+k)*h) x<2^B → iterar (i*h) x<2^(B+k*R)) := by
  induction k generalizing B with
  | zero => simp
  | succ k ih =>
    obtain ⟨hr',he⟩ := girar_sin_tope hr ((i+k)*h)
    rw [←he] at hR
    have hz : iterar ((i+k.succ)*h) x=iterar ((i+k)*h) y := by
      rw [Nat.add_succ,Nat.succ_mul,add_comm _ h,sumar,hh]
    rw [hz,Nat.succ_mul]
    constructor
    · intro ht
      rw [←add_assoc]
      exact razon_bits hr' hR ((ih B).1 ht)
    · intro ht
      rw [←desacuerdos_sim] at hR
      have hu := razon_bits hr'.inversa hR ht
      rw [add_comm (k*R),←add_assoc]
      exact (ih (B+R)).2 hu

theorem desde_centro (hr : Rotacion n x y) (hh : iterar h x=y)
    (hR : 3^(desacuerdos n x y/2)≤2^R) (hx : iterar (a/2*h) x<2^b)
    (i : ℕ) (hi : i≤a) : iterar (i*h) x<2^(b+(a+1)/2*R) := by
  by_cases ht : a/2 ≤ i
  · have hw := (cadena_bits hr hh hR (a/2) (i-a/2) b).1 hx
    rw [Nat.add_sub_of_le ht] at hw
    exact hw.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.mul_le_mul_right R (by omega)) _))
  have hw := (cadena_bits hr hh hR i (a/2-i) b).2
  rw [Nat.add_sub_of_le (by omega : i≤a/2)] at hw
  exact (hw hx).trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_right R (by omega)) _))

theorem cuenta_separada (hr : Rotacion n x y) (he : Separados n h a L)
    (ha : 0<a) :
    ∃ i, i<a ∧ desacuerdos L (iterar (i*h) x) (iterar (i*h) y)≤desacuerdos n x y/a := by
  by_contra! hn
  have hw := sum_le_sum (s:=range a) (fun i hi => Nat.succ_le_of_lt (hn i (mem_range.mp hi)))
  have ht := hw.trans (suma_ventanas hr he)
  rw [sum_const,card_range,smul_eq_mul,mul_comm] at ht
  exact Nat.not_succ_le_self _ ((Nat.le_div_iff_mul_le ha).mpr ht)

theorem plazo_centrado (hr : Rotacion n x y) (hh : iterar h x=y)
    (hR : 3^(desacuerdos n x y/2)≤2^R) (hx : iterar (a/2*h) x<2^b)
    (he : Separados n h a L) (ha : 0<a) :
    L<plazoD (b+(a+1)/2*R) (desacuerdos n x y/a) := by
  obtain ⟨i,hi,hd⟩ := cuenta_separada hr he ha
  have hu := desde_centro hr hh hR hx i hi.le
  have hv := desde_centro hr hh hR hx (i+1) hi
  rw [Nat.succ_mul,add_comm _ h,sumar,hh] at hv
  exact plazo_desacuerdos hu hv hd (girar_sin_tope (girar_sin_tope hr (i*h)).1 L).1.distinta

theorem plazo_separado (hr : Rotacion n x y) (hh : iterar h x=y)
    (hR : 3^(desacuerdos n x y/2)≤2^R) (hx : x<2^b)
    (he : Separados n h a L) (ha : 0<a) :
    L<plazoD (b+(a+1)/2*R) (desacuerdos n x y/a) := by
  let c := a/2*h
  let j := n-c%n
  obtain ⟨hg,hd⟩ := girar_sin_tope hr j
  have hm : iterar c (iterar j x)=x := by
    rw [←fase_modulo hg.vuelta c,←sumar,Nat.sub_add_cancel (Nat.mod_lt _ hr.longitud).le,hr.vuelta]
  have hy : iterar h (iterar j x)=iterar j y := by rw [←sumar,add_comm,sumar,hh]
  rw [←hd] at hR ⊢
  exact plazo_centrado hg hy hR (show iterar c (iterar j x)<2^b by rw [hm]; exact hx) he ha

theorem plazo_orden {g r u : ℕ} (hr : Rotacion (g*r) x y) (hh : iterar (g*u) x=y)
    (hu : r.Coprime u) (hR : 3^(desacuerdos (g*r) x y/2)≤2^R) (hx : x<2^b) :
    g<plazoD (b+(r+1)/2*R) (desacuerdos (g*r) x y/r) := by
  have h0 : 0<r := (Nat.pos_of_mul_pos_left hr.longitud)
  exact plazo_separado hr hh hR hx (Separados.por_orden h0 hu) h0

#print axioms cadena_bits
#print axioms cuenta_separada
#print axioms plazo_separado
#print axioms plazo_orden
end Camaleonas
