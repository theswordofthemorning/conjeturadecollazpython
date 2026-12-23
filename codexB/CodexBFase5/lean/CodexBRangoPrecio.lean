import CodexBVentanaRacional

/- Codex B · Se elige un intervalo de precios inversos. Su extremo
   superior ya quedó cubierto por el efecto acumulado de los +1 en
   un prefijo fijo. El coste de elegir el intervalo es una constante. -/
namespace CodexBRangoPrecio
open Salidas Reinicios CodexBArbolCima CodexBAlturaPrecio
variable {p q r s x y i j k h t d K b n : ℕ}

def Cubre (x i r s : ℕ) := r*3^peso i x*x≤s*2^i*iterar i x

def Entre (p q r s w i : ℕ) := p*3^w<q*2^i ∧ s*2^i<r*3^w

theorem Cubre.sigue (g : Cubre x i r s) (h : i≤j) : Cubre x j r s := by
  unfold Cubre at *
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have u := BasesPadres.cota d (iterar i x)
  rw [sumar,Cota.sumaPeso,pow_add,pow_add]
  linarith only [Nat.mul_le_mul_right (3^peso d (iterar i x)) g,Nat.mul_le_mul_left (s*2^i) u]

theorem arriba (e : Llega b j x) (g : Cubre x i r s) (l : i≤j) (f : 0<x)
    (t : s*2^(j+d)<r*3^(peso j x+k)) : 2^d*x<3^k*(b+1) := by
  have w := g.sigue l
  unfold Cubre at w
  rw [e.1] at w
  rw [pow_add,pow_add] at t
  apply Nat.lt_of_mul_lt_mul_left (a:=s*2^j)
  linarith only [Nat.mul_lt_mul_of_pos_right t f,Nat.mul_le_mul_right (3^k) w]

theorem abajo (e : Llega b j x) (a : t≤K)
    (g : CodexBAjustaRamas.C x K*q*128^h≤b+1) :
    q*2^(j+(10*h+12+6*t)) ≤ 3^(peso j x+(2*h+2+t)) := by
  have p := pos (fin e)
  have u := (Nat.mul_le_mul_left (2^j) g).trans (CodexBAlturaPrecio.cota e)
  have w : q*2^(j+(12+6*K)+7*h) ≤ 3^peso j x := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^620*x)
    rw [pow_add,pow_add,pow_mul]
    unfold CodexBAjustaRamas.C at u
    exact le_trans (by generalize 2^620*x=v;change _≤2^j*(v*2^(12+6*K)*q*(2^7)^h);exact le_of_eq (by ring)) u
  have m : 2^(3*h)≤3^(2*h+2+t) := by
    apply le_trans _ (Nat.pow_le_pow_right (show 0<3 by decide) (by omega : 2*h≤2*h+2+t))
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [pow_add (3:ℕ)]
  apply le_trans _ (Nat.mul_le_mul w m)
  rw [mul_assoc,←pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem ajusta (u : 0<x) (a : 0<p) (c : 0<q) (m : p*s<r*q) (g : Cubre x i r s) :
    ∃ A, 0<A ∧ ∀ b j h, Llega b j x → A*128^h≤b+1 →
      ∃ t d, 10*(h+q)+12+6*t≤d ∧
        2^d*x<3^(2*(h+q)+2+t)*(b+1) ∧
        Entre p q r s (peso j x+(2*(h+q)+2+t)) (j+d) := by
  obtain ⟨K,v⟩ := CodexBVentanaRacional.intervalo c m
  let B := CodexBAjustaRamas.C x K*q*128^q
  have bp : 0<B := by unfold B CodexBAjustaRamas.C;positivity
  refine ⟨B+2^i*x,Nat.add_pos_left bp _,?_⟩
  intro b j h e l
  have h' := (Nat.le_mul_of_pos_right _ (by positivity : 0<128^h)).trans l
  have f : i≤j := by
    by_contra! d
    have z := (CodexBReservaCaja.cota x j).trans (Nat.mul_le_mul_right x
      (Nat.pow_le_pow_right (by decide) d.le))
    have := e.1
    omega
  have t : q≤p*3^(peso j x+(2*(h+q)+2)) :=
    le_trans (by omega : q≤peso j x+(2*(h+q)+2)) ((Nat.lt_pow_self
      (by decide : 1<3)).le.trans (Nat.le_mul_of_pos_left _ a))
  obtain ⟨t,z,n,w,y⟩ := v _ t
  rw [add_assoc] at w y
  have f' : CodexBAjustaRamas.C x K*q*128^(h+q)≤b+1 := by
    rw [add_comm h,pow_add,←mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right B (2^i*x))).trans l
  have d' := ((abajo e z f').trans (Nat.le_mul_of_pos_left _ a)).trans_lt w
  have l' : j+(10*(h+q)+12+6*t)<n :=
    lt_of_not_ge (fun l=>d'.not_ge (Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide) l)))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show j≤n by omega)
  exact ⟨t,d,by omega,arriba e g f u y,w,y⟩

end CodexBRangoPrecio

#print axioms CodexBRangoPrecio.Cubre.sigue
#print axioms CodexBRangoPrecio.ajusta
