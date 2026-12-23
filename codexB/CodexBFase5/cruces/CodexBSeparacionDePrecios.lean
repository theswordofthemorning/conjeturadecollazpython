import CodexBPrecioDeTres

/- Codex B · El tamaño físico y la pendiente en la fecha 16.
   Si B>A y y≤x, la distancia entre pendientes obliga a que el
   origen x sea pequeño. Se calcula un umbral común. -/
namespace CodexBSeparacionDePrecios
open Salidas Reinicios CodexBPrecioDeTres CodexBTrazo
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y d h q A B c : ℕ}

theorem fecha (a : x%589824∈QuinceMenos.pendientes)
    (t : iterar d y=iterar 16 x) (l : y<x) : d<2*peso d y := by
  have g : x ≤ iterar 16 x := by
    have f : 2^16≤3^peso 16 x :=
      le_trans (by decide : 2^16≤3^11) (Nat.pow_le_pow_right (by decide) (peso_padre a))
    exact Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right x f).trans (BasesPadres.cota _ _)) (by positivity)
  by_contra! u
  have m := CodexBTamanoSocio.amplifica (b:=0)
    (show Trazo d (peso d y) y (iterar 16 x) from ⟨t,rfl⟩) (by omega)
  simp only [pow_zero,one_mul] at m
  omega

theorem adelanto (t : iterar d y=iterar 16 x) (l : y<x)
    (p : peso d y≤peso 16 x+h) :
    (2^d*3^(peso 16 x+h-peso d y))*x<
      (2^16*3^h)*(x+2^(d-peso d y)) := by
  let w := peso 16 x
  let v := peso d y
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (3^v))
  calc
    3^v*(2^d*3^(w+h-v)*x) = (2^d*3^h)*(3^w*x) := by
      rw [show 3^v*(2^d*3^(w+h-v)*x)=(2^d*(3^v*3^(w+h-v)))*x by ring,
        ←pow_add,Nat.add_sub_of_le p,pow_add];ring
    _ ≤ (2^d*3^h)*(2^16*iterar 16 x) := Nat.mul_le_mul_left _ (BasesPadres.cota _ _)
    _ ≤ (2^16*3^h)*(2^d*(iterar d y+1)) := by
      rw [t,show 2^d*3^h*(2^16*iterar 16 x)=2^16*3^h*(2^d*iterar 16 x) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    _ ≤ (2^16*3^h)*(3^v*(y+2^(d-v))) :=
      Nat.mul_le_mul_left _ (RelojPar.altos _ _)
    _ < (2^16*3^h)*(3^v*(x+2^(d-v))) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
        (Nat.add_lt_add_right l _) (by positivity)) (by positivity)
    _ = 3^v*(2^16*3^h*(x+2^(d-v))) := by ring

def Brecha (A c B d p : ℕ) := A<B → A*2^(d-p)≤c*(B-A)
instance (A c B d p : ℕ) : Decidable (Brecha A c B d p) := by
  unfold Brecha;infer_instance

theorem orden (g : Brecha A c B d q) (f : B*x<A*(x+2^(d-q))) (l : c≤x) :
    B≤A := by
  by_contra! u
  have v := (g u).trans (Nat.mul_le_mul_right (B-A) l)
  rw [Nat.mul_sub, mul_comm x B,mul_comm x A] at v
  rw [mul_add] at f
  have t := Nat.mul_le_mul_right x u.le
  omega

set_option maxHeartbeats 5000000 in
theorem margen : ∀ w : Fin 17, 11≤w.val → ∀ p : Fin 20, p.val≤w.val+3 →
    ∀ d : Fin 39, p.val≤d.val → d.val<2*p.val →
      Brecha 1769472 700 (2^d.val*3^(w.val+3-p.val)) d.val p.val := by decide +kernel

theorem alta (a : x%589824∈QuinceMenos.pendientes)
    (t : iterar d y=iterar 16 x) (l : y<x) (c : 700≤x)
    (p : peso d y≤peso 16 x+3) : False := by
  have b := peso_padre a
  have g := cota 16 x
  have u := fecha a t l
  have v := margen ⟨peso 16 x,by omega⟩ b ⟨peso d y,by omega⟩ p
    ⟨d,by omega⟩ (cota d y) u
  exact l.ne (tres a t p (orden v (adelanto t l p) c)).1

end CodexBSeparacionDePrecios
#print axioms CodexBSeparacionDePrecios.fecha
#print axioms CodexBSeparacionDePrecios.adelanto
#print axioms CodexBSeparacionDePrecios.orden
#print axioms CodexBSeparacionDePrecios.margen
#print axioms CodexBSeparacionDePrecios.alta
