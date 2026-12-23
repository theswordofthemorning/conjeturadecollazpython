import CodexBTrazo

/- Codex B · Si hay un único paso impar, dar una vuelta completa
   de posiciones es suficiente para todo destino. Si el reloj es
   más corto, algún destino queda fuera de cada resto prefijado. -/
namespace CodexBUnaPosicion
open Salidas Reinicios Finset CodexBTrazo CodexBVentanaTernaria
variable {x y d r k i a b : ℕ}

theorem paso (l : i<d) (v : 0<y) (h : 2^i+3*r ≡ 2^d*y [MOD 3^(k+1)]) :
    ∃ x, 0<x ∧ x ≡ r [MOD 3^k] ∧ Trazo d 1 x y := by
  have a : 2^i<2^d*y :=
    (Nat.pow_lt_pow_right (by decide : 1<2) l).trans_le (Nat.le_mul_of_pos_right _ v)
  have u := h.of_dvd (show 3∣3^(k+1) by rw [pow_succ'];exact dvd_mul_right _ _)
  unfold Nat.ModEq at u
  let x := (2^d*y-2^i)/3
  have e : 2^d*y=2^i+3*x := by unfold x;omega
  rw [e,pow_succ'] at h
  have t : 3*r ≡ 3*x [MOD 3*3^k] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h
  exact ⟨x,by omega,(Nat.ModEq.mul_left_cancel' (by decide : 3≠0) t).symm,construye l e⟩

theorem basta (g : y%3≠0) (u : largo k≤d) (r : ℕ) :
    ∃ x, 0<x ∧ x ≡ r [MOD 3^k] ∧ Trazo d 1 x y := by
  obtain ⟨i,l,h⟩ := colocado (CodexBPasoTernario.unidad y g d) r k
  exact paso (l.trans_le u) (by omega) h

def unidades (k : ℕ) := (range (largo k)).image (fun i=>3*(i/2)+i%2+1)

theorem cantidad (k : ℕ) : (unidades k).card=largo k := by
  rw [unidades,card_image_of_injOn,card_range]
  intro x _ y _ t
  dsimp at t
  omega

theorem margen (h : a∈unidades k) : a%3≠0 ∧ a<3^(k+1) := by
  obtain ⟨i,l,rfl⟩ := mem_image.mp h
  have v := mem_range.mp l
  unfold largo at v
  rw [pow_succ']
  omega

theorem necesario (h : ∀ y, y%3≠0 → ∃ x, x ≡ r [MOD 3^k] ∧ Trazo d 1 x y) :
    largo k≤d := by
  have u : unidades k⊆(range d).image (fun i=>2^i%3^(k+1)) := by
    intro a p
    obtain ⟨q,f⟩ := margen p
    obtain ⟨j,m,_,e⟩ := CodexBPasoTernario.ajusta (show (a+3*r)%3≠0 by omega)
      (CodexBPasoTernario.unidad 1 (by decide) d) 0 (k+1)
    rw [mul_one,mul_comm (2^j)] at e
    obtain ⟨x,b,t⟩ := h (2^j) (by
      simpa only [mul_one] using CodexBPasoTernario.unidad 1 (by decide) j)
    obtain ⟨i,l,v⟩ := ecuacion t
    have w : 2^i+3*x ≡ a+3*r [MOD 3^(k+1)] := by
      rw [←v,e]
      exact Nat.add_mul_mod_self_left _ _ _
    have z : 3*x ≡ 3*r [MOD 3^(k+1)] := by rw [pow_succ'];exact b.mul_left' 3
    exact mem_image.mpr ⟨i,mem_range.mpr l,Eq.trans (Nat.ModEq.add_right_cancel z w) (Nat.mod_eq_of_lt f)⟩
  simpa only [cantidad,card_range] using (card_le_card u).trans card_image_le

end CodexBUnaPosicion

#print axioms CodexBUnaPosicion.paso
#print axioms CodexBUnaPosicion.basta
#print axioms CodexBUnaPosicion.necesario

