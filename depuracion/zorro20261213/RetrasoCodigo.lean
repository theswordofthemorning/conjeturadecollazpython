/- La altura binaria del índice no basta como plazo. Se construyen
   infinitas alturas con fallo hasta tres fechas después de la altura. -/
import FechaElegida
namespace RetrasoCodigo
open EntrarBloques PrimerCodigo InduccionImpares

def escala (m : Nat) := 8^(13+18*m)
def indice (m : Nat) := (128*escala m-25)/81
def altura (m : Nat) := 3*(13+18*m)

theorem residuo (m : Nat) : escala m%81=35 := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    unfold escala at *
    rw [Nat.mul_succ,← Nat.add_assoc 13 (18*m) 18,Nat.pow_add,Nat.mul_mod,ih]

theorem franja (m : Nat) :
    2^(altura m)≤indice m ∧ indice m<2^(altura m+1) := by
  have q : 2^(altura m)=escala m := by
    unfold altura escala
    rw [Nat.pow_mul]
  have g : 0<escala m := Nat.pow_pos (by decide)
  unfold indice
  rw [Nat.pow_succ',q]
  omega

theorem formula (m : Nat) :
    Datos (indice m) 1 ((32*escala m-1)/3) (8^(13+18*m+1)*1) := by
  have h := residuo m
  have g : 0<escala m := Nat.pow_pos (by decide)
  rw [Nat.mul_one,Nat.pow_succ']
  change Datos _ _ _ (8*escala m)
  unfold Datos indice
  omega

theorem demora (m : Nat) :
    Elegido (2*indice m+1) ∧ ¬BajaPropia (2*indice m+1) (altura m+3) := by
  have d := formula m
  exact ⟨elegido d,FechaElegida.inferior d (by decide) (by unfold altura; omega)⟩

end RetrasoCodigo
#print axioms RetrasoCodigo.residuo
#print axioms RetrasoCodigo.franja
#print axioms RetrasoCodigo.demora
