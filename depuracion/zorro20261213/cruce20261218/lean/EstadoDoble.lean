import Demora

/-!
  Pareja ordenada, también al terminar en empate. La distancia d se
  mide después de igualar las pendientes de los dos afines. Son cuatro
  movimientos y el exponente sólo puede bajar al partir por lo menos de uno.
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Steering

def quieto (k : ℕ) (d : ℤ) (b : ℕ) :=
  ((3:ℤ)^b*d+b-3^k*b)/2

def crece (d : ℤ) := (3*d+1)/2

def baja (k : ℕ) (d : ℤ) := (d-3^k)/2

structure Lugar where
  k : ℕ
  d : ℤ
  deriving DecidableEq

def lugar (p q : Pt) : Lugar :=
  let k := q.1-p.1
  ⟨k, offset k p q⟩

def par (b : ℕ) (p : Pt) := lift p b % 2

variable {p q : Pt} {k b : ℕ}

theorem orden (h : p.1 < q.1) (b : ℕ) : (adv b p).1 ≤ (adv b q).1 := by
  rw [adv_level,adv_level]
  omega

theorem combinacion (h : q.1=p.1+k) (b : ℕ) :
    (lift q b:ℤ) = 3^k * (lift p b:ℤ) + offset k p q := by
  unfold offset lift
  rw [h,pow_add]
  push_cast
  ring

theorem desfase (h : q.1=p.1+k) (b : ℕ) :
    offset k p q%2 = (par b q + (par b p:ℤ))%2 := by
  have y := combinacion h b
  have e : (3:ℤ)^k%2=1 := by
    have u : ∀ j : ℕ, (3:ℤ)^j%2=1 := by
      intro j
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ,Int.mul_emod,ih]; decide
    exact u k
  have a := congrArg (·%2) y
  rw [Int.add_emod,Int.mul_emod,e,one_mul] at a
  unfold par
  omega

theorem avanza (p : Pt) (b : ℕ) :
    2 * ((adv b p).2:ℤ) = 3^par b p * (lift p b:ℤ) + par b p := by
  exact_mod_cast adv_state p b

theorem mismo (h : q.1=p.1+k) (e : par b p = par b q) :
    lugar (adv b p) (adv b q) = ⟨k,quieto k (offset k p q) (par b p)⟩ := by
  have hs : (adv b q).1-(adv b p).1=k := by
    unfold par at e; rw [adv_level,adv_level]; omega
  simp only [lugar,hs,Lugar.mk.injEq,true_and,quieto]
  have hy : 2 * offset k (adv b p) (adv b q) =
      3^par b p*offset k p q + par b p - 3^k * (par b p:ℤ) := by
    rw [offset,mul_sub,avanza,mul_left_comm (2:ℤ) (3^k),avanza,←e,combinacion h]
    ring
  omega

theorem sube_uno (h : q.1=p.1+k) (hp : par b p=0) (hq : par b q=1) :
    lugar (adv b p) (adv b q) = ⟨k+1,crece (offset k p q)⟩ := by
  have hs : (adv b q).1-(adv b p).1=k+1 := by
    unfold par at hp hq; rw [adv_level,adv_level]; omega
  simp only [lugar,hs,Lugar.mk.injEq,true_and,crece]
  have hy : 2 * offset (k+1) (adv b p) (adv b q) = 3*offset k p q + 1 := by
    rw [offset,mul_sub,avanza,mul_left_comm (2:ℤ) (3^(k+1)),avanza,hp,hq,
      combinacion h,pow_succ (3:ℤ) k]
    ring
  omega

theorem baja_uno (h : q.1=p.1+(k+1)) (hp : par b p=1) (hq : par b q=0) :
    lugar (adv b p) (adv b q) = ⟨k,baja k (offset (k+1) p q)⟩ := by
  have hs : (adv b q).1-(adv b p).1=k := by
    unfold par at hp hq; rw [adv_level,adv_level]; omega
  simp only [lugar,hs,Lugar.mk.injEq,true_and,baja]
  have hy : 2 * offset k (adv b p) (adv b q) = offset (k+1) p q - 3^k := by
    rw [offset,mul_sub,avanza,mul_left_comm (2:ℤ) (3^k),avanza,hp,hq,
      combinacion h,pow_succ (3:ℤ) k]
    ring
  omega

def Ramas (K : ℕ) (d : ℤ) (u v : Lugar) :=
  if d%2=0 then u = ⟨K+1, d/2⟩ ∧ v = ⟨K+1,(3*d+1-3^(K+1))/2⟩
  else u = ⟨K+2, crece d⟩ ∧ v = ⟨K,baja K d⟩

theorem ramas (h : q.1=p.1+(k+1)) {b c : ℕ} (hb : par b p=0)
    (hc : par c p=1) (hq : par b q + par c q=1) :
    Ramas k (offset (k+1) p q) (lugar (adv b p) (adv b q))
      (lugar (adv c p) (adv c q)) := by
  have hd := desfase h b
  unfold Ramas
  split
  · have e := mismo h (show par b p=par b q by omega)
    have f := mismo h (show par c p=par c q by omega)
    simp [e,f,hb,hc,quieto]
  exact ⟨sube_uno h hb (by omega),baja_uno h hc (by omega)⟩

theorem opciones (h : q.1=p.1+(k+1)) :
    let d := offset (k+1) p q
    let l := lugar (adv 0 p) (adv 0 q)
    let r := lugar (adv 1 p) (adv 1 q)
    Ramas k d l r ∨ Ramas k d r l := by
  have hp : par 0 p + par 1 p = 1 := adv_complement p
  have hq : par 0 q + par 1 q = 1 := adv_complement q
  by_cases he : par 0 p=0
  · exact .inl (ramas h he (by omega) hq)
  exact .inr (ramas h (by omega) (by omega) (by omega))

#print axioms opciones
#print axioms mismo
#print axioms sube_uno
#print axioms baja_uno
#print axioms desfase
end TresPistas
