import CodexBSignoDeLasRamas

/- Codex B · Se conserva el último viajero menor del brazo
   contrario. Lo que queda después de su primera pieza ya no
   puede ganar en pendiente a la ruta del candidato. -/
namespace CodexBSesentaYSiete
open CodexBTextoDeUves CodexBFilasDeLectura CodexBSignoDeLasRamas
open CodexBRedDeOmar CodexBRutaAbierta CodexBRelojesDeRama
variable {x y z a b : ℕ} {L K : List Pieza} {d : Pieza}

theorem diferencia (p : factor K L≤factor L K) (q : largo K≤largo L+a)
    (g : 2^(14*a)<3^b) : total K<total L+b := by
  by_contra! e
  have u := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) e
  have w := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.mul_le_mul_left 14 q)
  apply p.not_gt
  unfold factor
  calc
    _ ≤ 2^(14*(largo L+a))*3^total L := Nat.mul_le_mul_right _ w
    _ = 2^(14*largo L)*(2^(14*a)*3^total L) := by rw [mul_add,pow_add,mul_assoc]
    _ < 2^(14*largo L)*(3^b*3^total L) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right g (by positivity)) (by positivity)
    _ ≤ _ := by rw [mul_comm (3^b),←pow_add];exact Nat.mul_le_mul_left _ u

theorem tritos (p : lee L x z) (q : lee K y z) (h : x≤y) (g : enlace d a y)
    (u : largo L≤7) (v : paso d+largo K≤9) (k : paso d+largo K≤largo L+7) :
    precio d+total K≤total L+67 := by
  have c : factor K L≤factor L K :=
    le_of_not_gt (fun t=>h.not_gt ((compara_ramas q p (by omega) (by omega)).mpr t))
  rcases CodexBBandaDeCatorce.precioMax g with m|m
  · have := diferencia c (by omega : largo K≤largo L+6) (by decide : 2^(14*6)<3^53)
    omega
  have := diferencia c (by omega : largo K≤largo L+5) (by decide : 2^(14*5)<3^45)
  omega

def Ventana (x : ℕ) :=
  ∃ y z L K, y<x ∧ lee L x z ∧ lee K y z ∧ largo L≤7 ∧ largo K≤9 ∧ total K≤total L+67

theorem recorta (p : lee L x z) (q : lee K y z) (h : y<x)
    (u : largo L≤7) (v : largo K≤9) (k : largo K≤largo L+7) : Ventana x := by
  induction K generalizing y with
  | nil =>
    rw [lee] at q
    have := (CodexBSufijoDeCinco.sube (CodexBRutaAbierta.abre p)).1
    omega
  | cons d K ih =>
    rw [largo] at v k
    obtain ⟨w,g,r⟩ := (show ∃ w, enlace d y w ∧ lee K w z from q)
    rcases le_or_gt x w with l|l
    · exact ⟨y,z,L,d::K,h,p,q,u,v,tritos p r l g u v k⟩
    exact ih r l (by omega) (by omega)

theorem criterio : ¬Minima x ↔ Ventana x := by
  constructor
  · intro t
    obtain ⟨y,z,i,j,h,l,⟨L,_,rfl,p⟩,⟨K,_,rfl,q⟩⟩ :=
      not_not.mp (mt CodexBNoventaYOcho.minimo.mpr t)
    unfold Cota at l
    exact recorta p q h (by omega) (by omega) (by omega)
  rintro ⟨y,z,L,K,h,p,q,_⟩ g
  exact h.not_ge (g y ⟨z,_,_,CodexBRutaAbierta.abre p,CodexBRutaAbierta.abre q⟩)

end CodexBSesentaYSiete
#print axioms CodexBSesentaYSiete.diferencia
#print axioms CodexBSesentaYSiete.tritos
#print axioms CodexBSesentaYSiete.criterio
