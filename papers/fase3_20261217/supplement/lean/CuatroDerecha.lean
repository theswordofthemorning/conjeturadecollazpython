import InicioDerecha
import IntervaloVisitantes
namespace CuatroDerecha
open Salidas RaicesGrafo ProgresionesVisitante InicioDerecha

def Cita (k H J : Nat) := ∃ i, i≤H ∧ Reloj k J (iterar i (81*k+20))

def valido (i r : Nat) (p : Fila) : Bool :=
  let t := 2^i
  let a := 81*3^(TresUnos.peso i (81*r+20))
  let b := iterar i (81*r+20)
  let g := Nat.gcd a p.a
  (p.q*a < p.a*t || p.q*b+p.a*p.s < p.a*r+p.q*p.b) && b%g==p.b%g

theorem necesaria {i r u : Nat} {p : Fila} (pos : 0<p.a) (w : Dato p (r+2^i*u)
    (iterar i (81*(r+2^i*u)+20))) : valido i r p=true := by
  have tr := traslacion 81 20 i r u
  rw [show r+2^i*u=2^i*u+r by omega] at w
  rw [tr] at w
  obtain ⟨v,h,b⟩ := w
  simp only [valido,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  let a := 81*3^(TresUnos.peso i (81*r+20))
  let z := iterar i (81*r+20)
  rw [Nat.add_comm (_*u)] at b
  change z+a*u=p.a*v+p.b at b
  constructor
  · change p.q*a<p.a*2^i ∨ p.q*z+p.a*p.s<p.a*r+p.q*p.b
    by_cases s : p.q*a<p.a*2^i
    · exact Or.inl s
    have d := Nat.mul_le_mul_right u (Nat.le_of_not_gt s)
    have e := Nat.mul_lt_mul_of_pos_left h pos
    have t := congrArg (fun n => p.q*n) b
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm p.a p.q] at e
    rw [Nat.mul_assoc,Nat.mul_assoc] at d
    rw [Nat.mul_add,Nat.mul_add] at t
    omega
  let g := Nat.gcd a p.a
  have f := congrArg (fun n => n%g) b
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left a p.a) u),
    Nat.add_zero,Nat.mod_mod,Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right a p.a) v),
    Nat.zero_add,Nat.mod_mod] at f
  exact f

set_option maxHeartbeats 1500000 in
theorem cuatro : ∀ i ∈ List.range 5, 0<i → ∀ r ∈ List.range (2^i),
    (tabla 4).filter (valido i r)=[] := by decide +kernel

theorem hasta (k : Nat) : Cita k 4 4 ↔ k%27=12 := by
  rw [← InicioDerecha.cuatro]
  constructor
  · rintro ⟨i,h,d⟩
    by_cases e : i=0
    · subst i; exact d
    rw [progresiones] at d
    obtain ⟨p,f,t⟩ := d
    have g := (IntervaloVisitantes.propiedades f).1
    let r := k%2^i
    have c : valido i r p=true := by
      apply necesaria (u:=k/2^i) (by omega)
      unfold r
      rw [Nat.mod_add_div]; exact t
    have a := List.mem_filter.mpr (And.intro f c)
    rw [cuatro i (List.mem_range.mpr (by omega)) (by omega) r
      (List.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide))))] at a
    contradiction
  exact fun b => ⟨0,by decide,b⟩

#print axioms necesaria
#print axioms cuatro
#print axioms hasta
end CuatroDerecha
