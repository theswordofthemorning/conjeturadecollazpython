/- Coste desde un sitio cualquiera del representante. El suelo r se
   mantiene aunque el sitio de partida pueda ser mayor. -/
import UmbralRetorno
import VisitaIntermedia
namespace Franjas.Frecuencia
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral Cuenta Estrecha
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 140000

theorem costoLocal {r x i : Nat} (p : ∀ k≤i, r≤iterar k x) :
    (3*r-i)*(2^i*iterar i x) ≤ 3*r*(3^peso i x*x) := by
  induction i with
  | zero => simp [iterar,peso]
  | succ i ih =>
    have g := ih fun k hk => p k (by omega)
    have s := p i (by omega)
    rw [(ultimo i x).1,(ultimo i x).2,Nat.pow_succ,Nat.pow_add,Nat.mul_assoc]
    rcases marcha (iterar i x) with ⟨a,e⟩|⟨a,e⟩
    · rw [a,Nat.pow_zero,Nat.mul_one,←e]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) g
    rw [a,Nat.pow_one,←e,Nat.mul_left_comm _ (2^i)]
    have m : (3*r-(i+1))*(3*iterar i x+1)≤3*((3*r-i)*iterar i x) := by
      by_cases d : 3*r≤i
      · rw [Nat.sub_eq_zero_of_le (by omega : 3*r≤i+1),Nat.zero_mul]; omega
      have f : 3*r-i=(3*r-(i+1))+1 := by omega
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 3,f,Nat.add_mul,Nat.one_mul]
      omega
    apply Nat.le_trans (Nat.mul_le_mul_left _ m)
    rw [Nat.mul_left_comm _ 3,Nat.mul_left_comm (2^i)]
    exact Nat.le_trans (Nat.mul_le_mul_left 3 g) (Nat.le_of_eq (by ac_rfl))

theorem cercania {r x q : Nat} (hr : 0<r) (s : ∀ k≤q, r≤iterar k x)
    (e : 256*q≤r) (u : 768*2^q≤769*3^peso q x) (v : 768*3^peso q x≤769*2^q) :
    768*x ≤ 769*iterar q x ∧ 767*iterar q x ≤ 769*x := by
  have h := pendiente x q
  have a := Nat.mul_le_mul_right x u
  have b := Nat.mul_le_mul_right x v
  rw [Nat.mul_assoc,Nat.mul_assoc] at a b
  have z : 767*r≤256*(3*r-q) := by omega
  have t := Nat.le_trans (Nat.mul_le_mul_right (2^q*iterar q x) z) (by
    rw [Nat.mul_assoc 256]
    exact Nat.mul_le_mul_left 256 (costoLocal s))
  rw [Nat.mul_assoc,Nat.mul_left_comm 256] at t
  have w := Nat.le_of_mul_le_mul_left (show r*(767*(2^q*iterar q x)) ≤
      r*(768*(3^peso q x*x)) from by
    calc
      _ = 767*(r*(2^q*iterar q x)) := by ac_rfl
      _ ≤ _ := t
      _ = _ := by rw [←Nat.mul_assoc (3*r),Nat.mul_right_comm 3 r, show 3*256=768 by decide]; ac_rfl) hr
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos q)
    rw [Nat.mul_left_comm,Nat.mul_left_comm (2^q) 769]
    exact Nat.le_trans a (Nat.mul_le_mul_left _ h)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos q)
  rw [Nat.mul_left_comm,Nat.mul_left_comm (2^q) 769]
  exact Nat.le_trans w b

theorem mismo {r L x q : Nat} (hr : 0<r) (s : ∀ k≤q, r≤iterar k x)
    (e : 256*q≤r) (u : 768*2^q≤769*3^peso q x) (v : 768*3^peso q x≤769*2^q)
    (h : x≤9*r) (t : r≤1024*2^L) (b : x%81=iterar q x%81)
    (c : Coincide L x (iterar q x)) : iterar q x=x := by
  obtain ⟨j,k⟩ := cercania hr s e u v
  let y := iterar q x
  change 768*x ≤ 769*y at j
  change 767*y ≤ 769*x at k
  change x%81 = y%81 at b
  change Coincide L x y at c
  have a := Nat.two_pow_pos L
  have z := identidad c
  have cop : Nat.Coprime (2^L) (3^peso L y) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  have m : Nat.Coprime 81 (2^L) := Nat.Coprime.pow_right _ (by decide)
  have f : 2^L ∣ 3^peso L y*(x-y) :=
    ⟨iterar L x-iterar L y,by rw [Nat.mul_sub,Nat.mul_sub]; omega⟩
  have g : 2^L ∣ 3^peso L y*(y-x) :=
    ⟨iterar L y-iterar L x,by rw [Nat.mul_sub,Nat.mul_sub]; omega⟩
  have d := m.mul_dvd_of_dvd_of_dvd (by omega : 81 ∣ x-y) (cop.dvd_of_dvd_mul_left f)
  have l := m.mul_dvd_of_dvd_of_dvd (by omega : 81 ∣ y-x) (cop.dvd_of_dvd_mul_left g)
  change y=x
  rcases Nat.lt_trichotomy x y with r|r|r
  · have := Nat.le_of_dvd (by omega) l; omega
  · exact r.symm
  have := Nat.le_of_dvd (by omega) d; omega

theorem acotada {r j k m : Nat} (h : j<k) (e : iterar k r=iterar j r)
    (b : ∀ a<k, iterar a r≤m) : ∀ a, iterar a r≤m := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases t : a<k
    · exact b a t
    have u := ih (j+(a-k)) (by omega)
    rw [←Cuarta.sumar,←e,Cuarta.sumar,show k+(a-k)=a by omega] at u
    exact u

#print axioms costoLocal
#print axioms cercania
#print axioms mismo
#print axioms acotada
end Franjas.Frecuencia
