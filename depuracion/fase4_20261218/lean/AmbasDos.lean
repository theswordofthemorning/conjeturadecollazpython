import SiguienteDos

/- Se sabe V=-2 módulo 3^(3h+1). Dos visitantes de reloj 3h+1
   cubren las dos posibles paridades del sitio V. -/
namespace FinalDos
open Salidas Reinicios HuellaPar ImparesSocio
variable {h u V b x j z : ℕ}

theorem ciclo_cinco (h : ℕ) :
    PuenteFases.referencia (3*h) 5=5 ∧ PuenteFases.peso (3*h) 5=2*h := by
  induction h with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih =>
    rw [Nat.mul_succ,Nat.mul_succ 2,(suma_ref _ _ _).1,
        (suma_ref _ _ _).2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

def bajo (h u : ℕ) := 2^(3*h)*u-1
def alto (h u : ℕ) := 2^(3*h)*(3^(h+2)*u)-5

theorem vecinos_dos (a : 1≤h) (p : V+2=3^(3*h+1)*u) :
    0<bajo h u ∧ bajo h u<alto h u ∧
    V=3*iterar (3*h) (bajo h u)+1 ∧ iterar (3*h) (alto h u)=3*V+1 := by
  have t : 1≤u := by by_contra! g;rw [show u=0 by omega,mul_zero] at p;omega
  have w : 8≤2^(3*h)*u :=
    le_trans (Nat.pow_le_pow_right (show 0<2 by decide) (show 3≤3*h by omega))
      (Nat.le_mul_of_pos_right _ t)
  have f : 9*(2^(3*h)*u)≤2^(3*h)*(3^(h+2)*u) := by
    rw [mul_left_comm 9]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (show 0<3 by decide) (show 2≤h+2 by omega)))
  have d : bajo h u+1=2^(3*h)*u := by unfold bajo;omega
  have e : alto h u+5=2^(3*h)*(3^(h+2)*u) := by unfold alto;omega
  have l := racha d
  have m := PuenteFases.traslado _ _ _ _ (by decide : 0<5) e
  rw [(ciclo_cinco h).1,(ciclo_cinco h).2,←mul_assoc,←pow_add,
    show 2*h+(h+2)=3*h+1+1 by omega,pow_succ',mul_assoc,←p] at m
  rw [pow_succ',mul_assoc,←l] at p
  omega

theorem ambas (a : 1≤h) (p : V+2=3^(3*h+1)*u) :
    let y := if V%2=0 then bajo h u else alto h u
    0<y ∧ y≤alto h u ∧ iterar (3*h+1) y=T V := by
  obtain ⟨v,w,c,e⟩ := vecinos_dos a p
  intro y
  unfold y
  split
  · refine ⟨v,w.le,?_⟩
    rw [sumar]
    change T _ = T _
    unfold T;split_ifs <;> omega
  · refine ⟨by omega,le_rfl,?_⟩
    rw [sumar,e]
    change T _ = T _
    unfold T;split_ifs <;> omega

theorem una_fecha (a : 1≤h) (p : iterar j x+2=3^(3*h+1)*u)
    (hb : 1≤b) (q : alto h u*b < x) :
    ∃ y>0, y<x ∧ y*b<x ∧ iterar (3*h+1) y=iterar (j+1) x := by
  obtain ⟨t,f,e⟩ := ambas a p
  have l := lt_of_le_of_lt (Nat.mul_le_mul_right b f) q
  exact ⟨_,t,lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb) l,l,by rw [sumar j];exact e⟩

theorem exacta (a : 1≤h) (p : iterar j x+2=3^(3*h+1)*u)
    (q : alto h u<x) (e : ¬cita x x j) :
    cita x x (j+1) ∧ ∀ i<j+1, ¬cita x x i := by
  obtain ⟨y,s,l,_,t⟩ := una_fecha a p (b:=1) le_rfl (by simpa)
  exact ⟨⟨y,3*h+1,s,l,t⟩,fun i hi => previo e (by omega)⟩

#print axioms ciclo_cinco
#print axioms vecinos_dos
#print axioms ambas
#print axioms una_fecha
#print axioms exacta
end FinalDos
