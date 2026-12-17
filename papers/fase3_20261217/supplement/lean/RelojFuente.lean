/- Reloj de la bifurcación en el origen distinguido. El parámetro
   d es el exponente de dos en s+1 menos dos. -/
import InduccionImpares
import SalidaTerminal

namespace RelojFuente
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal IndiceTerminal
open FechasTerminales ComponenteTerminal SalidaTerminal

def Reloj (s n d : Nat) :=
  ∃ v, s+1=2^(d+2)*v ∧ v%2=1 ∧ 36*n+27=3^(d+2)*v

def Entrada (x n d : Nat) :=
  ∃ a u, (x=a ∨ x=2*a+1) ∧ a+1=2^d*(2*u) ∧ u%2=1 ∧ 12*n+9=3^d*u

variable {s n l d a i x t : Nat}

theorem reloj (p : Fuente n s) : ∃ d, Reloj s n d := by
  obtain ⟨⟨r,v,h,o,e⟩,u⟩ := FuenteTerminal.valor p
  match r with
  | 0 => omega
  | 1 => omega
  | d+2 => exact ⟨d,v,h,o,e⟩

theorem inicial (q : Indice s l) (p : Reloj s n d) : Entrada (9*l+2) n d := by
  obtain ⟨v,h,o,e⟩ := p
  rw [Nat.pow_add,Nat.mul_comm (2^d),Nat.mul_assoc] at h
  rw [Nat.pow_add,Nat.mul_comm (3^d),Nat.mul_assoc] at e
  refine ⟨T s,3*v,?_,?_,by omega,?_⟩
  · rcases q.2.2 with u|u <;> unfold T <;> split <;> omega
  · rw [show 2*(3*v)=6*v by omega,Nat.mul_left_comm]
    unfold T
    split <;> omega
  rw [Nat.mul_left_comm]
  omega

theorem avanzar (p : Entrada x n (d+1)) : Entrada (T x) n d := by
  obtain ⟨a,u,g,h,o,e⟩ := p
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (2^d) 2] at h
  rw [Nat.pow_succ',Nat.mul_assoc] at e
  refine ⟨T a,3*u,?_,?_,by omega,?_⟩
  · unfold T; split <;> split <;> omega
  · rw [show 2*(3*u)=6*u by omega,Nat.mul_left_comm]
    unfold T; split <;> omega
  rw [Nat.mul_left_comm]
  omega

theorem fecha (p : Entrada x n d) (r : i≤d) : Entrada (iterar i x) n (d-i) := by
  induction i generalizing x d with
  | zero => exact p
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (avanzar p) (by omega)

theorem final (p : Entrada x n 0) : x=24*n+17 ∨ x=2*(24*n+17)+1 := by
  obtain ⟨a,u,g,h,o,e⟩ := p
  simp at h e
  omega

theorem vertical (n : Nat) : Baja (2*(24*n+17)+1) (24*n+17) :=
  Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,3*(36*n+27),
    ⟨2,12*n+9,by omega,by omega,by omega⟩,by omega⟩))

theorem alcanza (p : Entrada x n 0) : Ruta x (24*n+17) := by
  rcases final p with rfl|rfl
  · exact mismo _
  exact uno (vertical _)

theorem limite {b : Nat} (g : 0<a) (r : Ruta a b) : b≤a := by
  obtain ⟨j,z⟩ := r
  induction z with
  | fin => omega
  | paso p _ ih =>
    obtain ⟨y,u,_⟩ := menor g p
    exact Nat.le_trans (ih y) (by omega)

theorem antes (p : Entrada x n (d+1)) : ¬Ruta x (24*n+17) := by
  obtain ⟨a,u,g,h,o,e⟩ := p
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (2^d) 2] at h
  rw [Nat.pow_succ',Nat.mul_assoc] at e
  have b := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 2≤3) d)
  rintro ⟨j,r⟩
  cases r with
  | fin => omega
  | @paso _ m _ _ f r =>
    have v := limite (menor (by omega) f).1 (show Ruta m _ from ⟨_,r⟩)
    unfold Baja at f
    omega

theorem exacto {H : Nat} (q : Indice s l) (p : Reloj s n d) :
    (∃ i, i≤H ∧ Ruta (iterar i (9*l+2)) (24*n+17)) ↔ d≤H := by
  constructor
  · rintro ⟨i,h,r⟩
    by_cases b : d≤H
    · exact b
    have w := fecha (i:=i) (inicial q p) (by omega)
    rw [show d-i=(d-i-1)+1 by omega] at w
    exact False.elim (antes w r)
  intro h
  refine ⟨d,h,alcanza ?_⟩
  simpa using fecha (inicial q p) (Nat.le_refl d)

#print axioms reloj
#print axioms inicial
#print axioms fecha
#print axioms exacto
end RelojFuente
