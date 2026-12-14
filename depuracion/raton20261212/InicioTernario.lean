/- Una obstrucción a la reunión durante una subida, sin enumerar ramas. -/
import UnPasoMas
namespace InicioTernario
open Salidas TresUnos MapaFamilias

theorem peso_suma (i j x : Nat) :
    peso (i+j) x = peso i x + peso j (iterar i x) := by
  induction i generalizing x with
  | zero => simp [peso, iterar]
  | succ i ih =>
    rw [Nat.succ_add, peso, peso, iterar, ih]
    omega

theorem cotas (j x : Nat) :
    3^(peso j x) * (x+1) ≤ 2^j * (iterar j x+1) ∧
    2^j * (iterar j x+1) ≤ 3^(peso j x) * x + 3^j := by
  induction j generalizing x with
  | zero => simp [peso,iterar]
  | succ j ih =>
    obtain ⟨hl,hu⟩ := ih (T x)
    have hp : 3^(peso j (T x)) ≤ 3^j := by
      rw [Nat.mul_add, Nat.mul_one] at hl
      omega
    have h1 : 3^(x%2)*(x+1) ≤ 2*(T x+1) := by
      unfold T
      have : x%2=0 ∨ x%2=1 := by omega
      rcases this with h|h <;> rw [h] <;> simp <;> omega
    have h2 : 2*T x ≤ 3^(x%2)*x+1 := by
      unfold T
      have : x%2=0 ∨ x%2=1 := by omega
      rcases this with h|h <;> rw [h] <;> simp <;> omega
    rw [iterar,peso,Nat.pow_add,show 2^(j+1)=2*2^j from Nat.pow_succ',Nat.pow_succ 3]
    constructor
    · have hh := Nat.mul_le_mul_left (3^peso j (T x)) h1
      grind
    · have hh := Nat.mul_le_mul_left (3^peso j (T x)) h2
      grind

theorem suelo (j x b : Nat) (h : 3^(peso j x)*b < iterar j x) :
    2^j*b < x := by
  induction j generalizing x b with
  | zero => simpa [peso,iterar] using h
  | succ j ih =>
    rw [peso, Nat.pow_add, Nat.mul_assoc, iterar] at h
    have ha := ih (T x) (3^(x%2)*b) h
    rw [Nat.pow_succ', Nat.mul_assoc]
    unfold T at ha
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
    · rw [h] at ha
      simp at ha
      omega
    · rw [h] at ha
      rw [Nat.mul_left_comm, Nat.pow_one] at ha
      simp at ha
      omega


theorem imposible {p q l k b R D : Nat} (hp : 0 < p)
    (hpq : p ≤ q) (hl : l < k) (hk : R*b = D*k)
    (hb : q*b < p+q*l)
    (hc : R*(p+q*l+1) ≤ D*(p+q*k+1)) (hr : 0 < R) : False := by
  have hbl : b ≤ l := by
    apply Nat.le_of_not_gt; intro h
    have := Nat.mul_le_mul_left q (show l+1 ≤ b by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hd : D < R := by
    have hx := Nat.mul_lt_mul_of_pos_left (show b < k by omega) hr
    rw [hk] at hx
    exact Nat.lt_of_mul_lt_mul_left (by simpa only [Nat.mul_comm k] using hx : k*D < k*R)
  have h0 : R*(q*b) = D*(q*k) := by rw [Nat.mul_left_comm,hk,Nat.mul_left_comm]
  have h1 := Nat.mul_le_mul_left R (Nat.mul_le_mul_left q hbl)
  have h2 := Nat.mul_lt_mul_of_pos_right hd (show p+1 > 0 by omega)
  grind

theorem salto {p q k l A h v : Nat} (hp : 0 < p) (hpq : p ≤ q)
    (hl : l < 3^A*k)
    (hr : 2^v*(iterar (h+v) (p+q*l)+1) = 3^v*(p+q*(3^A*k)+1)) :
    A+v < peso (h+v) (p+q*l) := by
  let a := p+q*l
  let t := peso h a
  let w := iterar h a
  let s := peso v w
  have he : 2^v*(iterar v w+1) = 3^v*(p+q*(3^A*k)+1) := by
    simpa only [sumar] using hr
  have hm : 3^v*(q*(3^A*k)) < 3^s*w := by
    have hu : 2^v*(iterar v w+1) ≤ 3^s*w+3^v := (cotas v w).2
    have ht := Nat.mul_pos (show 0 < 3^v from Nat.pow_pos (by decide)) hp
    rw [he, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hu
    omega
  have hc : 3^(peso (h+v) a)*(a+1) ≤ (2^h*3^v)*(p+q*(3^A*k)+1) := by
    have h1 := (cotas (h+v) a).1
    rw [sumar, Nat.pow_add, Nat.mul_assoc, he, ← Nat.mul_assoc] at h1
    exact h1
  change A+v < peso (h+v) a
  apply Nat.lt_of_not_ge
  intro hn
  let z := 3^(A+v-peso (h+v) a)*k
  have hz : 3^(peso (h+v) a)*z = 3^v*(3^A*k) := by
    unfold z
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hn,
        Nat.pow_add, Nat.mul_comm (3^A), Nat.mul_assoc]
  have hf : 3^t*(q*z) < w := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^s)
    have hw : 3^s*(3^t*(q*z)) = 3^v*(q*(3^A*k)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (3^s), ← Nat.pow_add,
          show t+s = peso (h+v) a by rw [peso_suma], Nat.mul_left_comm, hz,
          Nat.mul_left_comm q]
    rw [hw]
    exact hm
  have hlower := suelo h a (q*z) hf
  rw [Nat.mul_left_comm] at hlower
  have heq : 3^(peso (h+v) a)*(2^h*z) = (2^h*3^v)*(3^A*k) := by
    rw [Nat.mul_left_comm,hz, Nat.mul_assoc]
  exact imposible hp hpq hl heq hlower hc (Nat.pow_pos (by decide))


theorem proteccion {p q k l A j v : Nat} (hp : 0 < p) (hpq : p ≤ q)
    (hl : l < 3^A*k) (hr : ∃ z, p+q*(3^A*k)+1 = 2^v*z)
    (he : iterar j (p+q*l) = iterar v (p+q*(3^A*k))) :
    A+v < peso j (p+q*l) := by
  obtain ⟨z,hz⟩ := hr
  have hu : 2^v * (iterar j (p+q*l)+1) = 3^v * (p+q*(3^A*k)+1) := by
    rw [he, UnPasoMas.racha hz, hz, Nat.mul_left_comm]
  by_cases h : j ≤ v
  · have hw := UnPasoMas.hasta (x:=p+q*l) h
    rw [hu] at hw
    have ht := Nat.le_of_mul_le_mul_left hw (Nat.pow_pos (by decide))
    have := Nat.mul_lt_mul_of_pos_left hl (show q > 0 by omega)
    omega
  rw [← Nat.sub_add_cancel (show v ≤ j by omega)] at hu ⊢
  exact salto hp hpq hl hu

theorem cabeza (r : Nat) (hr : 1 ≤ r) (hs : r ≤ 96) :
    0 < iterar 5 r ∧ iterar 5 r ≤ 3^(peso 5 r + 1) := by
  have h : ∀ i : Fin 96, 0 < iterar 5 (i.val+1) ∧
      iterar 5 (i.val+1) ≤ 3^(peso 5 (i.val+1) + 1) := by decide +kernel
  have hh := h ⟨r-1,by omega⟩
  simpa only [show r-1+1=r by omega] using hh

theorem fila {r k l A v j : Nat} (hr : 1 ≤ r) (hs : r ≤ 96)
    (hl : l < 3^A*k)
    (hu : ∃ z, iterar 5 (familia r (3^A*k)) + 1 = 2^v*z)
    (he : iterar (5+j) (familia r l) = iterar (5+v) (familia r (3^A*k))) :
    A+v < peso j (iterar 5 (familia r l)) := by
  rw [sumar,sumar,UnPasoMas.cinco,UnPasoMas.cinco] at he
  rw [UnPasoMas.cinco] at hu ⊢
  exact proteccion (cabeza r hr hs).1 (cabeza r hr hs).2 hl hu he

theorem peso_max (j x : Nat) : peso j x ≤ j := by
  induction j generalizing x with
  | zero => simp [peso]
  | succ j ih =>
    rw [peso]
    have := ih (T x)
    omega

theorem arranque {r k l A u i j : Nat} (hr : 1 ≤ r) (hs : r ≤ 96)
    (hl : l < 3^A*k)
    (hu : ∃ z, iterar 5 (familia r (3^A*k)) + 1 = 2^u*z)
    (hi : i ≤ 5+u) (hj : 5 ≤ j) (hj' : j ≤ A) :
    iterar j (familia r l) ≠ iterar i (familia r (3^A*k)) := by
  intro he
  let v := i+(5-i)-5
  let d := j+(5-i)-5
  have hv : v ≤ u := by unfold v; omega
  have hd : d ≤ A := by unfold d; omega
  have h : iterar (5+d) (familia r l) = iterar (5+v) (familia r (3^A*k)) := by
    rw [show 5+d=j+(5-i) by unfold d; omega, show 5+v=i+(5-i) by unfold v; omega,
        sumar j, sumar i, he]
  obtain ⟨z,hz⟩ := hu
  have hc := fila hr hs hl (v:=v) ⟨2^(u-v)*z,by
      rw [hz, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hv]⟩ h
  have := peso_max d (iterar 5 (familia r l))
  omega

theorem corto {r k l i j : Nat}
    (hl : l < k) (hj : j < 5)
    (hu : iterar 5 (familia r k) ≤ iterar (i+(5-j)) (familia r k)) :
    iterar j (familia r l) ≠ iterar i (familia r k) := by
  intro he
  have hh : iterar 5 (familia r l) = iterar (i+(5-j)) (familia r k) := by
    rw [sumar, ← he, ← sumar, Nat.add_sub_of_le (show j ≤ 5 by omega)]
  rw [← hh,UnPasoMas.cinco,UnPasoMas.cinco] at hu
  have := Nat.mul_lt_mul_of_pos_left hl (show 0 < 3^(peso 5 r + 1) from Nat.pow_pos (by decide))
  omega

end InicioTernario
#print axioms InicioTernario.proteccion
#print axioms InicioTernario.fila
#print axioms InicioTernario.arranque
#print axioms InicioTernario.corto
