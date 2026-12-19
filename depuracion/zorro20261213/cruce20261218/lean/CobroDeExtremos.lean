import AlturaEnBanda

/-!
  Una marca de reserva pone la raíz del árbol sobre el umbral H.
  Los relojes se cobran desde el origen final z, respecto de H en
  el acelerado y de b en el clásico.
-/
namespace Rapidez
open Finset Ratón.Flexible
variable {a b c d e i j k r s t x y z n u v N L H K : ℕ}
local notation "U" => (10000000:ℕ)
local notation "W" => (1000000:ℕ)
local notation "A" => (24082246:ℕ)
local notation "B" => (17411012:ℕ)
noncomputable section
open CollatzPosDens CollatzLocal
open scoped Classical
variable {S : Finset ℕ} {V : ℕ → Prop}
open FourRoute CollatzPosDens.Level.FixedTime
open CollatzLocal.Fold Gate Ceiling

theorem Sobre.baja (h : Sobre a y x i) (hh : H≤a) : Sobre H y x i :=
  ⟨h.llega,fun k hk => hh.trans_lt (h.previa k hk)⟩

theorem minimo (h : Nodo a x r s c) : a≤x := by
  rcases Nat.eq_zero_or_pos r with rfl|hp
  · exact le_of_eq h.primera.llega.symm
  exact (h.primera.previa 0 hp).le

theorem superior (h : Nodo a x r s c) (hz : 2^(e-4)*x≤z)
    (hH : H<a) : 2^(s+(e-4))*H ≤ 3^r*z := by
  have hh : 2^s*H≤3^r*x :=
    (Nat.mul_le_mul_left _ (by omega : H≤a-1)).trans ((Nat.le_add_right ..).trans h.ancho.1)
  rw [Nat.add_comm s,pow_add,mul_assoc]
  exact (Nat.mul_le_mul_left _ hh).trans (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hz)

theorem inferior (h : Nodo a x r s c) (hz : 2^(e-4)*x≤z)
    (he : 11≤e) (ht : Trace b a 1 t) :
    2^(s+(e+t-7))*b ≤ 3^r*z := by
  have hv := superior h hz (show a-1<a by have := h.inicio;omega)
  have hb : 2^t*b ≤ 8*(a-1) := ht.bounds.1.trans (by have := h.inicio;norm_num;omega)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<8)
  calc
    _ = 2^(s+(e-4))*(2^t*b) := by
      rw [show 8=(2:ℕ)^3 by decide,←mul_assoc,←pow_add,
        ←mul_assoc,←pow_add,show 3+(s+(e+t-7))=s+(e-4)+t by omega]
    _ ≤ 2^(s+(e-4))*(8*(a-1)) := Nat.mul_le_mul_left _ hb
    _ ≤ _ := by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hv

theorem protege (h : Nodo a x r s c) (hb : Odd b) (ha : Odd a)
    (ht : Trace b a 1 t) (hH : H<a) (hbH : b≤H) (ho : Odd z)
    (he : 11≤e) (hf : Trace x z 2 e) (hs : Sobre x z x 2) (hz : 2^(e-4)*x≤z) :
    Enters H b z := by
  have hr := h.bits
  have hp := hb.pos
  have hw : Sobre H z a (2+r) :=
    (hs.baja (hH.le.trans (minimo h))).trans (h.primera.baja hH.le)
  have hv : Sobre H a b 1 := ⟨ht.accel hb ha,by
    intro i hi
    rw [show i=0 by omega,Function.iterate_zero_apply]
    exact hH⟩
  have hl := hw.trans hv
  have hm := (ht.trans h.camino).trans hf
  refine ⟨⟨_,hl.llega,hl.previa,?_⟩,_,Nat.le_floor ?_,hm.ordinary⟩
  · have hd := (pagos ho.pos (hp.trans_le hbH) (by omega) (superior h hz hH)).1
    have he' : (7:ℝ)≤((e-4:ℕ):ℝ) := by exact_mod_cast (show 7≤e-4 by omega)
    push_cast
    linarith only [he',hd]
  have hd := (pagos ho.pos hp (by omega) (inferior h hz he ht)).2
  have he' : t+e+3≤7*(e+t-7) := by omega
  have ht' : (t:ℝ)+e+3≤7*((e+t-7:ℕ):ℝ) := by exact_mod_cast he'
  push_cast
  linarith only [ht',hd]

#print axioms Sobre.baja
#print axioms minimo
#print axioms superior
#print axioms inferior
#print axioms protege
end
end Rapidez
