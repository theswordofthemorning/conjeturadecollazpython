import UltimoImpar

/- El pase se define sobre la clase. Si hay mejora estricta basta la
   comparación de pendientes. En igualdad se exige un visitante menor. -/
namespace PrecioLibre
open Salidas Reinicios

def precio (j v d p x y : Nat) : Prop :=
  2^d*3^v ≤ 2^j*3^p ∧ (2^d*3^v = 2^j*3^p → y<x)

def pase (j v u x z : Nat) : Prop :=
  ∃ d y, iterar d y=z ∧ peso d y≤v+u ∧ precio j v d (peso d y) x y

theorem traslada {j v d p x y u : Nat} (a : p≤v+u) (q : Nat) :
    precio j v d p (x+2^j*(3^u*q)) (y+2^d*(3^(v+u-p)*q)) ↔ precio j v d p x y := by
  have t : 2^d*3^v=2^j*3^p → 2^d*(3^(v+u-p)*q)=2^j*(3^u*q) := by
    intro e
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=p) (by decide : 0<3))
    rw [Nat.mul_left_comm (3^p),← Nat.mul_assoc (3^p),←Nat.pow_add,Nat.add_sub_of_le a,
        Nat.pow_add, Nat.mul_assoc (3^v), ←Nat.mul_assoc (2^d),e]
    ac_rfl
  unfold precio
  exact and_congr_right fun _ => forall_congr' (fun e=>by rw [t e]; omega)

theorem clase (j v u x z q : Nat) :
    pase j v u (x+2^j*(3^u*q)) (z+3^(v+u)*q) ↔ pase j v u x z := by
  constructor
  · rintro ⟨d,y,h,a,b⟩
    let s:=3^(v+u-peso d y)*q
    have e : 3^peso d y*s=3^(v+u)*q := by
      unfold s
      rw [←Nat.mul_assoc, ←Nat.pow_add, Nat.add_sub_of_le a]
    have l : 2^d*s≤y := by
      apply Nat.le_of_not_gt
      intro c
      have r:=FranjaPalabras.estricta d y s c
      rw [e,h] at r
      omega
    obtain ⟨t,tv⟩:=alzar d (y-2^d*s) s
    rw [Nat.sub_add_cancel l] at t tv
    rw [←tv,h,e] at t
    refine ⟨d,y-2^d*s,by omega, tv ▸ a,?_⟩
    rw [←tv,←traslada a q]
    change precio _ _ _ _ _ (y-2^d*s+2^d*s)
    rw [Nat.sub_add_cancel l]
    exact b
  rintro ⟨d,y,h,a,b⟩
  let s:=3^(v+u-peso d y)*q
  obtain ⟨t,tv⟩:=alzar d y s
  refine ⟨d,y+2^d*s,?_,by rwa [tv],?_⟩
  · rw [t,h]
    unfold s
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le a]
  rw [tv]
  exact (traslada a q).mpr b

theorem pares {j v d p x y u c : Nat} (b : precio j v d p x y)
    (a : p≤v+u) (h : 3^u < 2^(u+c+1)) : d+v≤j+p+c := by
  have t:=Nat.mul_le_mul_right (3^(v+u-p)) b.1
  rw [Nat.mul_assoc (2^j),←Nat.pow_add,Nat.add_sub_of_le a,Nat.pow_add 3 v u,
      ←Nat.mul_assoc (2^j)] at t
  have q:=Nat.mul_lt_mul_of_pos_left h
    (Nat.mul_pos (Nat.pow_pos (n:=j) (by decide : 0<2)) (Nat.pow_pos (n:=v) (by decide : 0<3)))
  have l:=Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : 2≤3) (v+u-p))) t) q
  rw [Nat.mul_right_comm (2^d),Nat.mul_right_comm (2^j),←Nat.pow_add,←Nat.pow_add] at l
  have e:=Nat.lt_of_mul_lt_mul_right l
  apply Nat.le_of_not_gt
  intro g
  exact Nat.not_le_of_lt e (Nat.pow_le_pow_right (by decide) (by omega))

theorem dieciseis {u : Nat} (h : u≤16) : 3^u<2^(u+9+1) := by
  have a : ∀ i<17, (3:Nat)^i<2^(i+9+1) := by decide +kernel
  exact a u (by omega)

theorem precio_mas {j v d p x y m b : Nat} :
    precio (j+m) (v+b) (d+m) (p+b) x y ↔ precio j v d p x y := by
  have r : 0<2^m*3^b := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have e : ∀ a c : Nat, 2^(a+m)*3^(c+b)=(2^a*3^c)*(2^m*3^b) := by
    intro a c
    rw [Nat.pow_add,Nat.pow_add]
    ac_rfl
  simp only [precio,e,Nat.mul_le_mul_right_iff r,Nat.mul_left_inj (Nat.ne_of_gt r)]

theorem sigue {j v u x z : Nat} (a : pase j v u x z) (m : Nat) :
    pase (j+m) (v+peso m z) u x (iterar m z) := by
  obtain ⟨d,y,h,l,b⟩:=a
  refine ⟨d+m,y,by rw [sumar,h],?_,?_⟩
  · rw [IntervaloVisita.suma,h]; omega
  rw [IntervaloVisita.suma,h]
  exact precio_mas.mpr b

#print axioms clase
#print axioms pares
#print axioms sigue
end PrecioLibre
