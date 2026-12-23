import CodexBUnaPosicion

/- Codex B · Fijar J bits y K tritos equivale, tras los J pasos
   iniciales de peso p, a fijar K+p tritos del destino intermedio. -/
namespace CodexBResiduoTrazo
open Salidas Reinicios CodexBTrazo CodexBVentanaTernaria
variable {x y d r k J K p w i n a b : ℕ}

def modulo (J K : ℕ) := 2^J*3^K

theorem tamano (h : r<2^J*b) : iterar J r<3^(peso J r)*b := by
  induction J generalizing r b with
  | zero => simpa [iterar,peso] using h
  | succ J ih =>
    rw [pow_succ',mul_assoc] at h
    rw [iterar,peso]
    rcases show r%2=0 ∨ r%2=1 by omega with u|u
    · rw [u,zero_add]
      apply ih
      unfold T
      split <;> omega
    rw [u,add_comm 1,pow_add,pow_one,mul_assoc]
    apply ih
    rw [mul_left_comm]
    unfold T
    split <;> omega

theorem avanza (r J K t : ℕ) :
    Trazo J (peso J r) (r+modulo J K*t)
      (iterar J r+3^(K+peso J r)*t) := by
  rw [modulo,mul_assoc,add_comm K,pow_add,mul_assoc]
  exact alzar _ _ _

theorem expresa (_l : r<modulo J K) (h : x%modulo J K=r) :
    peso J x=peso J r ∧ iterar J x ≡ iterar J r [MOD 3^(K+peso J r)] := by
  obtain ⟨t,e⟩ : ∃ t, x=r+modulo J K*t := ⟨_,by rw [←h,Nat.mod_add_div]⟩
  have a := avanza r J K t
  rw [e,a.1,a.2]
  exact ⟨rfl,Nat.add_mul_mod_self_left _ _ _⟩

theorem vuelve (l : r<modulo J K) (q : 0<b)
    (u : b ≡ iterar J r [MOD 3^(K+peso J r)]) :
    ∃ x, 0<x ∧ x%modulo J K=r ∧ Trazo J (peso J r) x b := by
  have v : iterar J r<3^(K+peso J r) := by rw [add_comm,pow_add];exact tamano l
  have e := Eq.trans u (Nat.mod_eq_of_lt v)
  obtain ⟨t,g⟩ : ∃ t, b=iterar J r+3^(K+peso J r)*t := ⟨_,by rw [←e,Nat.mod_add_div]⟩
  let x := r+modulo J K*t
  have f : Trazo J (peso J r) x b := by rw [g];exact avanza _ _ _ _
  have t0 : ∀ j, iterar j 0=0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j h => rw [iterar,show T 0=0 by decide,h]
  have p : 0<x := by
    have z := f.1
    by_contra! a
    rw [show x=0 by omega,t0] at z
    omega
  exact ⟨x,p,by rw [show x=_ by rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l],f⟩

def Todos (J K r d w : ℕ) := ∀ y, y%3≠0 →
  ∃ x, 0<x ∧ x%modulo J K=r ∧ Trazo d w x y

theorem paso_unico (l : r<modulo J K) :
    Todos J K r (J+d) (peso J r+1) ↔ largo (K+peso J r)≤d := by
  constructor
  · intro h
    apply CodexBUnaPosicion.necesario (r:=iterar J r)
    intro y g
    obtain ⟨x,_,u,t⟩ := h y g
    obtain ⟨v,a⟩ := expresa l u
    obtain ⟨b,c⟩ := corta t
    rw [v] at c
    rw [show peso d (iterar J x)=1 by omega] at b
    exact ⟨_,a,b⟩
  intro b y g
  obtain ⟨z,p,u,t⟩ := CodexBUnaPosicion.basta g b (iterar J r)
  obtain ⟨x,q,e,f⟩ := vuelve l p u
  exact ⟨x,q,e,junta f t⟩

end CodexBResiduoTrazo

#print axioms CodexBResiduoTrazo.tamano
#print axioms CodexBResiduoTrazo.vuelve
#print axioms CodexBResiduoTrazo.paso_unico

