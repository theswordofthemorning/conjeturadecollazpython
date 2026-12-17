/- Interpretación de los dos umbrales enteros para T. -/
import CruceAditivo
namespace UmbralAditivo
open Salidas PalabrasExcursion
variable {h u v a b x i : Nat}

def visita : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0,u,v,a,_,_ => if u≤v ∧ a=0 then 1 else 0
  | h+1,u,v,a,b,x => if u≤v ∧ a=0 then 1 else
      if x%2=0 then visita h (2*u) v a (2*b) (T x)
      else visita h (2*u) (3*v) (3*a-b) (2*b) (T x)

def Cruce (i u v a b x : Nat) :=
  u*2^i≤v*3^(cuenta i x) ∧ 3^(cuenta i x)*(b*x+a)≤b*2^i*iterar i x

theorem par (p : x%2=0) :
    Cruce (i+1) u v a b x ↔ Cruce i (2*u) v a (2*b) (T x) := by
  have q : 2*T x=x := by unfold T; split <;> omega
  unfold Cruce
  rw [cuenta,p,Nat.add_zero,Nat.pow_succ,iterar]
  rw [show 2*b*T x=b*x by rw [Nat.mul_right_comm,q,Nat.mul_comm]]
  rw [show 2*u*2^i=u*(2^i*2) by ac_rfl,show 2*b*2^i=b*(2^i*2) by ac_rfl]
  rfl

theorem impar (p : x%2≠0) :
    Cruce (i+1) u v a b x ↔ Cruce i (2*u) (3*v) (3*a-b) (2*b) (T x) := by
  have q : 2*T x=3*x+1 := by unfold T; split <;> omega
  unfold Cruce
  rw [cuenta,show x%2=1 by omega,Nat.pow_succ,Nat.pow_succ,iterar,
    show 2*u*2^i=u*(2^i*2) by ac_rfl,show 3*v*3^(cuenta i (T x))=
      v*(3^(cuenta i (T x))*3) by ac_rfl,show 2*b*2^i=b*(2^i*2) by ac_rfl]
  have z := Nat.mul_le_mul_left (2*b) (CapasPrefijos.multiplicador i (T x))
  have y := congrArg (fun t => b*3^(cuenta i (T x))*t) q
  by_cases t : b≤3*a
  · have w := Nat.sub_add_cancel t
    have g := congrArg (fun v => 3^(cuenta i (T x))*v) w
    grind
  have s := Nat.mul_le_mul_left (3^(cuenta i (T x))) (Nat.le_of_not_ge t)
  rw [show 3*a-b=0 by omega]
  grind

theorem cero : Cruce 0 u v a b x ↔ u≤v ∧ a=0 := by
  simp only [Cruce,cuenta,iterar,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
  omega

theorem exacta : visita h u v a b x=1 ↔ ∃ i, i≤h ∧ Cruce i u v a b x := by
  induction h generalizing x u v a b with
  | zero => simp [visita,cero]
  | succ h ih =>
    rw [visita]
    by_cases e : u≤v ∧ a=0
    · rw [if_pos e]
      exact ⟨fun _ => ⟨0,by omega,cero.mpr e⟩,fun _ => rfl⟩
    rw [if_neg e]
    split
    · rename_i p
      rw [ih]
      constructor
      · rintro ⟨i,g,t⟩
        exact ⟨i+1,by omega,(par p).mpr t⟩
      rintro ⟨_|i,g,t⟩
      · exact False.elim (e (cero.mp t))
      exact ⟨i,by omega,(par p).mp t⟩
    rename_i p
    rw [ih]
    constructor
    · rintro ⟨i,g,t⟩
      exact ⟨i+1,by omega,(impar p).mpr t⟩
    rintro ⟨_|i,g,t⟩
    · exact False.elim (e (cero.mp t))
    exact ⟨i,by omega,(impar p).mp t⟩

end UmbralAditivo
#print axioms UmbralAditivo.par
#print axioms UmbralAditivo.impar
#print axioms UmbralAditivo.exacta
