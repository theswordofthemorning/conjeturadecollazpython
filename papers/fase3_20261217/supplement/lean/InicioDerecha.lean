/- Visitantes del sitio inicial del lado derecho. Se eliminan filas
   incompatibles por pendiente, término inicial o congruencia. -/
import ProgresionesVisitante
namespace InicioDerecha
open ProgresionesVisitante

def posible (p : Fila) : Bool :=
  (p.a>81*p.q || p.b≥81*p.s+101) &&
    p.b%(Nat.gcd p.a 81)==20%(Nat.gcd p.a 81)

theorem necesaria {p : Fila} {k : Nat} (d : Dato p k (81*k+20)) : posible p=true := by
  obtain ⟨v,h,f⟩ := d
  simp only [posible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · by_cases t : p.a>81*p.q
    · exact Or.inl t
    have b := Nat.mul_le_mul_right v (Nat.le_of_not_gt t)
    rw [Nat.mul_assoc] at b
    omega
  have u := congrArg (fun n => n%(Nat.gcd p.a 81)) f
  have s := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right p.a 81) k
  have t := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left p.a 81) v
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd s, Nat.zero_add,Nat.mod_mod,
    Nat.add_mod, Nat.mod_eq_zero_of_dvd t, Nat.zero_add, Nat.mod_mod] at u
  exact u.symm

theorem seleccion (k J : Nat) : Reloj k J (81*k+20) ↔
    ∃ p ∈ (tabla J).filter posible, Dato p k (81*k+20) := by
  rw [progresiones]
  constructor
  · rintro ⟨p,g,h⟩
    exact ⟨p,List.mem_filter.mpr ⟨g,necesaria h⟩,h⟩
  rintro ⟨p,g,h⟩
  exact ⟨p,(List.mem_filter.mp g).1,h⟩

theorem tres (k : Nat) : ¬Reloj k 3 (81*k+20) := by
  rw [seleccion,show (tabla 3).filter posible=[] by decide +kernel]
  simp

theorem cuatro (k : Nat) : Reloj k 4 (81*k+20) ↔ k%27=12 := by
  rw [seleccion,show (tabla 4).filter posible=[⟨16,7,2187,992⟩] by decide +kernel]
  simp only [List.mem_singleton,exists_eq_left, Dato]
  constructor
  · rintro ⟨v,h,f⟩
    omega
  intro h
  exact ⟨k/27,by omega,by omega⟩

#print axioms necesaria
#print axioms seleccion
#print axioms tres
#print axioms cuatro
end InicioDerecha
