/- Separación de los relojes para cualquier salto positivo, incluso variable. -/
import SegundaImagen
import BarreraFranja

namespace Libres
open Salidas SieteRelojes Fuego

theorem cotas (h j : Nat) :
    2^(huella j h).2*h ≤ 2^j*(huella j h).1 ∧
    2^j*(huella j h).1 ≤ 3^(huella j h).2*h := by
  induction j generalizing h with
  | zero => simp [huella]
  | succ j ih =>
    have ha : 2^(h%2)*h ≤ 2*U h ∧ 2*U h ≤ 3^(h%2)*h := by
      unfold U
      rcases (show h%2=0 ∨ h%2=1 by omega) with hr|hr <;> rw [hr] <;> simp <;> omega
    obtain ⟨hi,hj⟩ := ih (U h)
    simp only [huella,Nat.pow_add,Nat.pow_succ',Nat.mul_assoc]
    constructor
    · have ht := Nat.mul_le_mul_left (2^(huella j (U h)).2) ha.1
      rw [Nat.mul_left_comm _ 2] at ht
      exact Nat.le_trans ht (Nat.mul_le_mul_left 2 hi)
    · have ht := Nat.mul_le_mul_left (3^(huella j (U h)).2) ha.2
      rw [Nat.mul_left_comm _ 2] at ht
      exact Nat.le_trans (Nat.mul_le_mul_left 2 hj) ht

theorem corta {h : Nat} (hh : h=1 ∨ h=2) (i : Nat) :
    2^(huella i h).2*h = 2^i*(huella i h).1 ∧ (huella i h).1≤2 := by
  rcases hh with rfl|rfl
  · rw [PruebaM.unos]; simp
  cases i with
  | zero => decide
  | succ i =>
    rw [huella,show U 2=1 by decide,PruebaM.unos,Nat.pow_succ]
    simp

theorem grande {h d : Nat} (hh : 0<h) (hd : 0<d) :
    2^(2*d)*h < origen h d ∧ origen h d ≤ 9^d*h := by
  have he := Fuego.forma (h:=h) (d:=d) hh
  have ha := congrArg (9^d * ·) (show 4*h-1+1=4*h by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at ha
  have h1 : 1≤9^d := Nat.pow_pos (by decide)
  have h2 := Nat.le_mul_of_pos_right (9^d) hh
  have hl : 2*4^d≤9^d := by
    cases d with
    | zero => omega
    | succ d =>
      rw [Nat.pow_succ,Nat.pow_succ]
      have := Nat.pow_le_pow_left (by decide : 4≤9) d
      omega
  have ht := Nat.mul_le_mul_right h hl
  rw [Nat.mul_assoc] at ht
  rw [Nat.pow_mul,show 2^2=4 by decide]
  omega

theorem nunca {h d i : Nat} (hh : h=1 ∨ h=2) (hd : 0<d) :
    ¬Igual h d i := by
  rintro ⟨he,hp⟩
  have hi := (corta hh i).1
  rw [he,hp,Nat.pow_add,Nat.mul_assoc] at hi
  have ht := (cotas (origen h d) i).1
  rw [←hi] at ht
  exact Nat.not_lt_of_le (Nat.le_of_mul_le_mul_left ht (Nat.pow_pos (by decide)))
    (grande (by omega) hd).1

#print axioms nunca

theorem controlar {x h j d w p y : Nat} (hh : 0<h) (hd : 0<d)
    (hw : w=(huella j (origen h d)).1) (hp : p=(huella j (origen h d)).2+2*d)
    (hy : 2^j*(y+w)=3^p*(x+h)) : w*x≤h*y := by
  have hu : 2^j*w≤3^p*h := by
    rw [hw,hp,Nat.pow_add,Nat.pow_mul,show 3^2=9 by decide,Nat.mul_assoc]
    exact Nat.le_trans (cotas (origen h d) j).2 (Nat.mul_le_mul_left _ (grande hh hd).2)
  have ht := Nat.mul_le_mul_right (x+h) hu
  rw [Nat.mul_assoc,Nat.mul_right_comm (3^p),←hy,Nat.mul_assoc] at ht
  have := Nat.le_of_mul_le_mul_left ht (Nat.pow_pos (by decide))
  rwa [Nat.mul_add,Nat.add_mul,Nat.add_le_add_iff_right,Nat.mul_comm y] at this

theorem crece (i x : Nat) : iterar i x ≤ 2^i*x := by
  induction i generalizing x with
  | zero => simp [iterar]
  | succ i ih =>
    rw [iterar,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (by unfold T; split <;> omega))

theorem separar {x h d A i j t : Nat} (hx : 0<x) (hh : h=1 ∨ h=2)
    (he : x+h=2^A*t) (hd : 0<d) (hi : i≤A) (hj : j≤A) (ht : 2^i*h<t) :
    iterar i x≠iterar j (destino x d) := by
  intro igualdad
  have h0 : 0<h := by omega
  have div (r : Nat) (hr : r≤A) : x+h=2^r*(2^(A-r)*t) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hr,he]
  have ha := imitar i h x _ (div i hi)
  have hb := visitante (d:=d) (datos (e:=j) (h:=origen h d)
      (b:=(huella j (origen h d)).1) (s:=(huella j (origen h d)).2) rfl)
    (Fuego.forma (h:=h) (d:=d) h0) h0 (div j hj)
  rw [←igualdad] at hb
  have hy := congrArg (2^j * ·) hb
  rw [Nat.mul_left_comm,←div j hj] at hy
  have hu := controlar h0 hd rfl rfl hy
  have hl := Nat.mul_le_mul_left h (crece i x)
  rw [←Nat.mul_assoc,Nat.mul_comm h (2^i)] at hl
  have hj' := Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_right (Nat.le_trans hu hl) hx) ht
  have hi' : (huella i h).1<t := by
    cases i with
    | zero => simpa [huella] using ht
    | succ i =>
      have := Nat.le_mul_of_pos_right (2^(i+1)) h0
      have := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : 1≤i+1)
      have := (corta hh (i+1)).2
      omega
  rw [←Nat.mul_assoc,Nat.mul_comm (3^_)] at ha hb
  have eq := PuentesP.residuos hi' hj' ha hb
  rw [eq,hb] at ha
  obtain ⟨he1,he2⟩ := Fuego.exponentes (Nat.eq_of_mul_eq_mul_right (by omega : 0<t) ha.symm)
  have e : j=i := by omega
  subst j
  exact nunca hh hd ⟨eq,he2⟩

#print axioms separar

def Demora (y A : Nat) :=
  ∀ d, 0<d → ∀ i j, i≤A → j≤A → iterar i y ≠ iterar j (destino y d)

theorem altura {x h A : Nat} (hh : h=1 ∨ h=2) (hx : 2^A*(2^A*2)≤x)
    (hc : 2^A ∣ x+h) : Demora x A := by
  obtain ⟨t,ht⟩ := hc
  have hp : 0<2^A := Nat.pow_pos (by decide)
  have hm : 2^A*(2^A*2)<2^A*t := by omega
  have hl := Nat.lt_of_mul_lt_mul_left hm
  have hn := Nat.mul_pos hp (Nat.mul_pos hp (by decide : 0<2))
  intro d hd i j hi hj
  apply separar (by omega) hh ht hd hi hj
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
    (by omega : h≤2)) hl

theorem creceR (x A : Nat) : 2^A*(2^A*2)≤destino x (A+1) := by
  induction A with
  | zero => rw [siguiente]; omega
  | succ A ih =>
    rw [siguiente,Nat.pow_succ',Nat.mul_assoc, Nat.mul_assoc,Nat.mul_left_comm (2^A) 2]
    omega

theorem visita (x k : Nat) (hx : 2^(k+1)*(2^(k+1)*2)≤x) :
    ∃ l, l<2^k ∧ Demora (destino x l) (k+1) := by
  let h := if x%2=0 then 2 else 1
  have hh : h=1 ∨ h=2 := by unfold h; split <;> omega
  let r := 2^(k+3)-(4*h-1)
  have hp : 0<2^k := Nat.pow_pos (by decide)
  have hr : r+4*h=2^(k+3)+1 := by unfold r; rw [Nat.pow_add]; omega
  have hu : (4*x+1)%8=r%8 := by
    rw [Nat.pow_add] at hr
    unfold h at hr
    split at hr <;> omega
  obtain ⟨l,t,hl,he⟩ := Banda.acotado (k:=k) (w:=4*x+1) (by omega) hu (by omega)
  rw [←escala] at he
  obtain ⟨q,_,hq⟩ := CotaRama.avanzar x l
  refine ⟨l,hl,altura hh (by omega) ⟨t+1,?_⟩⟩
  rw [show k+3=k+1+2 by omega,Nat.pow_add (m:=k+1)] at hr he
  rw [Nat.mul_succ]
  rw [Nat.mul_right_comm (2^(k+1)) 4] at he
  omega

theorem cada_rama (x N A : Nat) (hn : A+1≤N) (ha : 0<A) :
    ∃ l, N≤l ∧ l<N+2^(A-1) ∧ Demora (destino x l) A := by
  cases A with
  | zero => omega
  | succ k =>
    have hs := creceR (destino x (N-(k+1+1))) (k+1)
    rw [CotaRama.concatenar,Nat.sub_add_cancel hn] at hs
    obtain ⟨l,hl,hd⟩ := visita (destino x N) k hs
    rw [CotaRama.concatenar] at hd
    exact ⟨N+l,by omega,by simpa using Nat.add_lt_add_left hl N,hd⟩

#print axioms cada_rama
end Libres
