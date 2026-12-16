/- Prueba completa de nueve filas y paso de cualquier impar apto
   a una raíz aperiódica. -/
import FilasConos
namespace IndiceOnce.Conos
open Salidas Copa Semillas
set_option maxHeartbeats 2200000

def nueve (j : Nat) := [1467,625,959,1259,634,1867,1436,542,1453][j]?.getD 0

theorem pequena : Finita 3 16777216 7302707 14117462 21398072 1867 nueve := by
  constructor
  · decide
  · intro j hj
    have t : ∀ i : Fin 9, 0<nueve i.val ∧ nueve i.val≤1867 := by decide +kernel
    exact t ⟨j,hj⟩
  intro m hm
  have t : ∀ i : Fin 27, i.val%3=2 →
      16777216 * valor 3 nueve i.val ≤ 7302707 * valor 3 nueve (4*i.val) +
      Activa i.val * (Factor 14117462 21398072 i.val * minimo 3 nueve (Hija i.val)) := by
    decide +kernel
  exact t ⟨m,hm⟩

theorem tresQuintos {a n : Nat} (h : Raiz a) (r : a≤n) :
    n^3 < (9335*Cuenta a n)^5*a^3 := by
  have w : Pesos 3 5 16777216 7302707 14117462 21398072 :=
    ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact certificado w pequena h r

theorem volver {u y : Nat} (h : Entrada y u) : Libre u := by
  obtain ⟨k,g⟩ := reloj h.2.1
  intro j p e
  have z (l : Nat) : iterar (j*l) u=u := by
    induction l with
    | zero => simp [iterar]
    | succ l ih => rw [Nat.mul_succ,sumar,ih,e]
  have l : k+1≤j*(k+1) := Nat.le_mul_of_pos_left _ p
  obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le l
  have t := z (k+1)
  rw [r,sumar,llegada g] at t
  exact h.2.2 ⟨d,t⟩

theorem raizApta {y : Nat} (h : Apta y) : ∃ a, Raiz a ∧ Visita a y := by
  obtain ⟨u,p,t⟩ := ilimitadas h 0
  obtain ⟨k,e⟩ := reloj t.2.1
  have q := t.1.2.2
  by_cases r : u%3=2
  · exact ⟨u,⟨p,r,volver t⟩,k+1,llegada e⟩
  have d : iterar 1 (2*u)=u := by simpa [iterar] using (paso (x:=2*u) u (by omega))
  exact ⟨2*u,⟨by omega,by omega,anterior (volver t) d⟩,1+(k+1),by rw [sumar,d,llegada e]⟩

theorem inclusion {a y : Nat} (v : Visita a y) (n : Nat) : Cuenta a n≤Cuenta y n := by
  classical
  induction n with
  | zero => simp [Cuenta]
  | succ n ih =>
    rw [Cuenta,Cuenta]
    apply Nat.add_le_add ih
    by_cases t : Visita (n+1) a
    · have z : Visita (n+1) y := by
        obtain ⟨i,u⟩ := t
        obtain ⟨j,b⟩ := v
        exact ⟨i+j,by rw [sumar,u,b]⟩
      simp [Uno,t,z]
    simp [Uno,t]

theorem porClase {y t D A B C K p q : Nat} {v : Nat → Nat} (r : Apta y)
    (w : Pesos p q D A B C) (f : Finita t D A B C K v) :
    ∃ a, Raiz a ∧ Visita a y ∧ ∀ n, a≤n → n^p < (5*K*Cuenta y n)^q*a^p := by
  obtain ⟨a,h,e⟩ := raizApta r
  refine ⟨a,h,e,fun n s => Nat.lt_of_lt_of_le (certificado w f h s) ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (inclusion e n)) q)

#print axioms pequena
#print axioms tresQuintos
#print axioms volver
#print axioms raizApta
#print axioms inclusion
#print axioms porClase
end IndiceOnce.Conos
