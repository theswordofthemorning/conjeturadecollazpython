/- Cada fila finita comprueba el mínimo de tres representantes.
   Las filas se leen sobre los restos m=3j+2 del módulo 9t. -/
import PesosConos
namespace IndiceOnce.Conos
set_option maxHeartbeats 1900000

def valor (t : Nat) (v : Nat → Nat) (a : Nat) := v (a%(9*t)/3)

def minimo (t : Nat) (v : Nat → Nat) (m : Nat) :=
  min (valor t v m) (min (valor t v (m+3*t)) (valor t v (m+2*(3*t))))

structure Finita (t D A B C K : Nat) (v : Nat → Nat) : Prop where
  largo : 0<t
  cotas : ∀ j, j<3*t → 0<v j ∧ v j≤K
  filas : ∀ m, m<9*t → m%3=2 →
    D * valor t v m ≤ A * valor t v (4*m) +
      Activa m * (Factor B C m * minimo t v (Hija m))

variable {t D A B C K m a n p q : Nat} {v : Nat → Nat}

theorem tresRestos (z : Nat) :
    minimo t v m ≤ valor t v (m+3*t*z) := by
  have e : m+3*t*z = (m+3*t*(z%3))+(9*t)*(z/3) := by
    have h := congrArg (fun w => 3*t*w) (Nat.mod_add_div z 3)
    simp only [Nat.mul_add,←Nat.mul_assoc] at h
    rw [show 3*t*3=9*t by omega] at h
    omega
  unfold minimo valor
  rw [e,Nat.add_mul_mod_self_left]
  have l := Nat.mod_lt z (by decide : 0<3)
  rcases (show z%3=0 ∨ z%3=1 ∨ z%3=2 by omega) with h|h|h
  · rw [h,Nat.mul_zero,Nat.add_zero]
    exact Nat.min_le_left _ _
  · rw [h,Nat.mul_one]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  rw [h, Nat.mul_comm (3*t) 2]
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)

theorem alzarHija (x : a=m+9*t*n) (r : m%3=2) (s : a%9=m%9) :
    ∃ z, Hija a=Hija m+3*t*z := by
  have b := x
  rw [Nat.mul_assoc] at b
  unfold Hija
  rw [s]
  split
  · exact ⟨4*n,by rw [Nat.mul_comm 4 n,←Nat.mul_assoc,Nat.mul_assoc 3]; omega⟩
  split
  · exact ⟨2*n,by rw [Nat.mul_comm 2 n,←Nat.mul_assoc,Nat.mul_assoc 3]; omega⟩
  exact ⟨12*n,by rw [Nat.mul_comm 12 n,←Nat.mul_assoc,Nat.mul_assoc 3]; omega⟩

theorem todasFilas (f : Finita t D A B C K v) : Tabla D A B C K (valor t v) := by
  have ht := f.largo
  have ht9 : 0<9*t := by omega
  constructor
  · intro a _
    have := Nat.mod_lt a ht9
    exact f.cotas _ (by omega)
  intro a r
  let m := a%(9*t)
  have hm : m<9*t := Nat.mod_lt a ht9
  have s : m%9=a%9 := Nat.mod_mod_of_dvd a (Nat.dvd_mul_right 9 t)
  have mr : m%3=2 := by omega
  have paso : a=m+9*t*(a/(9*t)) := (Nat.mod_add_div _ _).symm
  obtain ⟨z,hz⟩ := alzarHija paso mr s.symm
  have l : valor t v m=valor t v a := by
    unfold valor
    rw [Nat.mod_eq_of_lt hm]
  have d : valor t v (4*m)=valor t v (4*a) := by
    unfold valor
    rw [Nat.mul_mod 4 m,Nat.mod_eq_of_lt hm,Nat.mul_mod 4 a]
  have z1 : Activa m=Activa a := by simp only [Activa,s]
  have z2 : Factor B C m=Factor B C a := by simp only [Factor,s]
  have e := f.filas m hm mr
  rw [l,d,z1,z2] at e
  apply Nat.le_trans e
  rw [hz]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (tresRestos z))) _

theorem certificado (w : Pesos p q D A B C) (f : Finita t D A B C K v)
    (h : Raiz a) (s : a≤n) : n^p < (5*K*Cuenta a n)^q*a^p := by
  have g := todasFilas f
  have u := Nat.pow_pos (n:=q) (g.rango a h.2.1).1
  exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ u) (potencia w g h s)

#print axioms tresRestos
#print axioms alzarHija
#print axioms todasFilas
#print axioms certificado
end IndiceOnce.Conos
