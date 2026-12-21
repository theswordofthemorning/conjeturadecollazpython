import FallosVentana

/- Ancho de la siguiente ventana y número de preimágenes.
   Las dos pérdidas polinómicas se mantienen separadas. -/
namespace Visitas
open Salidas Reinicios Real Finset
noncomputable section
variable {b w m L x y z u : ℕ}

structure Escala (b w m L : ℕ) : Prop where
  cabe : L≤m
  menor : 2^L * 2^b ≤ 3^w * 2^m
  mayor : 3^w * 2^m < 2*(2^L * 2^b)

theorem escala (h : Record b x) (g : 0 ≤ ancho m b x) (e : peso b x=w) :
    Escala b w m (largo m b x) := by
  have d : (2:ℝ)^ancho m b x = 3^w * 2^m / 2^b := by
    rw [ancho,rpow_sub (by norm_num : (0:ℝ)<2),rpow_natCast,razon,e,div_div_eq_mul_div,mul_comm]
  have t := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (Nat.floor_le g)
  have r := rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (Nat.lt_floor_add_one (ancho m b x))
  rw [d,rpow_natCast,le_div_iff₀ (by positivity)] at t
  rw [d,rpow_add (by norm_num : (0:ℝ)<2),rpow_one,rpow_natCast,
    div_lt_iff₀ (by positivity),mul_comm _ 2,mul_assoc] at r
  refine ⟨cabe h m,?_,?_⟩ <;> unfold largo
  · exact_mod_cast t
  · exact_mod_cast r

theorem amplitud (a : Escala b w m L) (p : Record b x)
    (hx : peso b x=w) (hz : peso b z=w) (v : u≤x) (t : x<u+2^m) (l : u≤z) :
    iterar b x < iterar b z + (b+3)*2^L := by
  have d := (MaximoPerdida.soporte (corta p) hx v t).2
  have f := (Nat.mul_le_mul_left (3^w) l).trans (BasesPadres.cota b z |>.trans' (by rw [hz]))
  have j : b * 2^b ≤ b*(2^L * 2^b) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
  rw [mul_add (3^w)] at d
  have q := a.mayor
  apply Nat.lt_of_mul_lt_mul_left (a:=2*2^b)
  rw [mul_add (2*2^b),show 2*2^b*((b+3)*2^L)=
    2*(b*(2^L*2^b))+6*(2^L*2^b) by ring,mul_assoc 2 (2^b),mul_assoc 2 (2^b)]
  omega

theorem grosor (a : Escala b w m L) (s : Finset ℕ)
    (h : ∀ x∈s, Record b x ∧ peso b x=w ∧ iterar b x=y) :
    2^L * #s ≤ (b+1) * 2^m := by
  have l := MaximoPerdida.largo (s:=s) (w:=w) (j:=b) (y:=y) (fun x hx =>
    ⟨corta (h x hx).1,(h x hx).2⟩)
  have t : 2^L*(#s-1) ≤ b*2^m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^b)
    calc
      _ = (2^L*2^b)*(#s-1) := by ring
      _ ≤ (3^w*2^m)*(#s-1) := Nat.mul_le_mul_right _ a.menor
      _ = (3^w*(#s-1))*2^m := by ring
      _ ≤ (b*2^b)*2^m := by
        apply Nat.mul_le_mul_right
        rw [mul_assoc 2] at l
        omega
      _ = _ := by ring
  have e : 2^L ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) a.cabe
  calc
    _ ≤ 2^L*(#s-1+1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [mul_add,mul_one,add_mul,one_mul];exact Nat.add_le_add t e

theorem reunir (a : Escala b w m L) (s : Finset ℕ)
    (h : ∀ x∈s, Record b x ∧ peso b x=w) :
    2^L * #s ≤ (b+1) * 2^m * #(s.image (iterar b)) := by
  let t := s.image (iterar b)
  have f : ∀ x∈s, iterar b x∈t := fun _ h => mem_image_of_mem _ h
  have c : (∑ y∈t, #({x∈s | iterar b x=y})) = #s := by
    simpa using (sum_fiberwise_of_maps_to f (fun _ => (1:ℕ)))
  rw [←c,mul_sum]
  have u := sum_le_card_nsmul t (fun y => 2^L * #({x∈s | iterar b x=y}))
    ((b+1)*2^m) (by
      intro y _
      apply grosor a _ (y:=y)
      intro x hx
      obtain ⟨e,v⟩ := mem_filter.mp hx
      exact ⟨(h _ e).1,(h _ e).2,v⟩)
  rw [nsmul_eq_mul,Nat.cast_id,mul_comm (#t)] at u
  exact u

end
end Visitas

#print axioms Visitas.escala
#print axioms Visitas.amplitud
#print axioms Visitas.grosor
#print axioms Visitas.reunir
