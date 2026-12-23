import CodexBRamasPares

/- Codex B · Elección del reloj y del peso de los nuevos prefijos.
   Se deja su origen por debajo de P, pero al llegar a P la parte
   multiplicativa es estrictamente menor que uno. -/
namespace CodexBAjustaRamas
open Salidas Reinicios CodexBArbolCima CodexBVentanaPotencias CodexBAlturaPrecio
variable {x y b j k h t K d n : ℕ}

def Ajuste (x b j k d : ℕ) :=
  3^(peso j x+k)<2^(j+d) ∧ 2^d*x<3^k*(b+1)

theorem arriba (e : Llega b j x) (l : x≤b)
    (p : 3*x*2^(j+d)<(3*x+1)*3^(peso j x+k)) :
    2^d*x<3^k*(b+1) := by
  have w := margen (show x< iterar j x by rw [e.1];omega)
  rw [e.1] at w
  apply Nat.lt_of_mul_lt_mul_left (a:=3*2^j)
  rw [pow_add,pow_add] at p
  linarith only [p,Nat.mul_le_mul_right (3^k) w]

def C (x K : ℕ) := 2^620*x*2^(12+6*K)

theorem abajo (e : Llega b j x) (a : t≤K)
    (g : C x K*128^h≤b+1) :
    2^(j+(10*h+12+6*t)) ≤ 3^(peso j x+(2*h+2+t)) := by
  have p := pos (fin e)
  have q := (Nat.mul_le_mul_left (2^j) g).trans (cota e)
  have w : 2^(j+(12+6*K)+7*h) ≤ 3^peso j x := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^620*x)
    rw [pow_add,pow_add,pow_mul]
    unfold C at q
    exact le_trans (by generalize 2^620*x=u;change _≤2^j*(u*2^(12+6*K)*(2^7)^h);exact le_of_eq (by ring)) q
  have m : 2^(3*h)≤3^(2*h+2+t) := by
    apply le_trans _ (Nat.pow_le_pow_right (show 0<3 by decide) (by omega : 2*h≤2*h+2+t))
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [pow_add (3:ℕ)]
  apply le_trans _ (Nat.mul_le_mul w m)
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ajusta (p : 0<x) :
    ∃ A, 0<A ∧ ∀ b j h, Llega b j x → x≤b → A*128^h≤b+1 →
      ∃ t d, 10*h+12+6*t≤d ∧ Ajuste x b j (2*h+2+t) d := by
  obtain ⟨K,w⟩ := ventana (by omega : 0<3*x)
  refine ⟨C x K,by unfold C;positivity,?_⟩
  intro b j h e l g
  obtain ⟨t,a,n,f,r⟩ := w (peso j x+(2*h+2)) (by omega)
  rw [add_assoc] at f r
  have u := (abajo e a g).trans_lt f
  have z : j+(10*h+12+6*t)<n := lt_of_not_ge (fun q=>u.not_ge (Nat.pow_le_pow_right (by decide) q))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show j≤n by omega)
  exact ⟨t,d,by omega,f,arriba e l r⟩

end CodexBAjustaRamas

#print axioms CodexBAjustaRamas.arriba
#print axioms CodexBAjustaRamas.abajo
#print axioms CodexBAjustaRamas.ajusta
