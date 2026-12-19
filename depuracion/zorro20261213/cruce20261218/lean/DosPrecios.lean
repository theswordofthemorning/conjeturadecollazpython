import RetornoPar

/-!
  Correcciones al cuadrado de una diferencia k entre recuentos.
  E controla la frecuencia mínima de cambios. U controla la máxima.
  Las desigualdades son para las dos continuaciones del mismo prefijo.
-/
namespace TresPistas
open Fuse Fuse.Linear

def E (k : ℕ) (d : ℤ) : ℤ :=
  let j := k/2
  if k%2=0 then 32*(2 + (hld k d:ℤ) + reserva j - recargo j)
  else 2 + 32*(hld k d:ℤ) + 16*(reserva j + (reserva (j+1):ℤ)) + J (3^(2*j)) 4 d

def U (k : ℕ) (d : ℤ) : ℤ :=
  if k%2=0 then 3 else 4-2*(hld k d:ℤ)

def lenta (p : Lugar) : ℤ := E p.k p.d - 94*(p.k:ℤ)^2
def rapida (p : Lugar) : ℤ := U p.k p.d + 3*(p.k:ℤ)^2

variable {j k : ℕ} {d : ℤ}

theorem E_par (j : ℕ) (d : ℤ) :
    E (2*j) d = 32*(2 + (hld (2*j) d:ℤ) + reserva j - recargo j) := by
  simp [E]

theorem E_impar (j : ℕ) (d : ℤ) :
    E (2*j+1) d = 2 + 32*(hld (2*j+1) d:ℤ) +
      16*(reserva j + (reserva (j+1):ℤ)) + J (3^(2*j)) 4 d := by
  dsimp only [E]
  rw [ite_eq_right (by omega),show (2*j+1)/2=j by omega]

theorem U_par (j : ℕ) (d : ℤ) : U (2*j) d=3 := by simp [U]

theorem U_impar (j : ℕ) (d : ℤ) :
    U (2*j+1) d = 4 - 2*(hld (2*j+1) d:ℤ) := by rw [U,ite_eq_right (by omega)]

theorem cota_E (k : ℕ) (d : ℤ) : 0 ≤ E k d := by
  obtain ⟨j,h|h⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
  · rw [h,E_par]
    have := reserva_min j
    have := limite_recargo j
    omega
  · rw [h,E_impar]
    omega

theorem cota_U (k : ℕ) (d : ℤ) : 0 ≤ U k d ∧ U k d ≤ 4 := by
  obtain ⟨j,h|h⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
  · rw [h,U_par]
    decide
  · rw [h,U_impar,reloj_impar]
    split <;> decide

def mueve (k : ℕ) (d : ℤ) := (3*d+1-3^k)/2

theorem credito_quieto (hk : 0<k) (hd : d%2=0) :
    hld k (d/2) + hld k (mueve k d) + 2 = 2*hld k d := by
  have e : (3:ℤ)^k%2=1 := by
    clear hk
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ,Int.mul_emod,ih]; decide
  apply holding.mean hk
  · omega
  · unfold mueve
    omega

theorem J_quieto (j : ℕ) (hd : d%2=0) :
    J (3^(2*j)) 4 (d/2) + J (3^(2*j)) 4 (mueve (2*j+1) d) ≤ 2*J (3^(2*j)) 4 d := by
  rw [mueve,pow_succ']
  exact J_espera hd

theorem ambas_quietas (hk : 0<k) (hd : d%2=0) :
    E k (d/2) + E k (mueve k d) + 64 ≤ 2*E k d ∧
    U k (d/2) + U k (mueve k d) ≤ 2*U k d + 4 := by
  have hc := credito_quieto hk hd
  obtain ⟨j,h|h⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
  · subst k
    simp only [E_par,U_par]
    omega
  · subst k
    have := J_quieto j hd
    simp only [E_impar,U_impar]
    omega

theorem impuesto (j : ℕ) (hd : d%2=1) :
    hld (2*j+1) (baja (2*j+1) d) + hld (2*(j+1)+1) (crece d) = 2 := by
  have ha : (3:ℤ)^(2*j+1)%8=3 := by exact_mod_cast tres j
  rw [reloj_impar,reloj_impar,baja,crece]
  split <;> split <;> omega

theorem alta_par (j : ℕ) (hd : d%2=1) :
    U (2*j+1) (baja (2*j+1) d) + U (2*(j+1)+1) (crece d) ≤
      2*U (2*(j+1)) d - 2 := by
  rw [U_impar,U_impar,U_par]
  have := impuesto j hd
  omega

theorem alta_impar (j : ℕ) (hd : d%2=1) :
    U (2*j) (baja (2*j) d) + U (2*(j+1)) (crece d) ≤ 2*U (2*j+1) d - 2 := by
  rw [U_par,U_par,U_impar,holding.odd (by omega) hd]
  decide

#print axioms cota_E
#print axioms cota_U
#print axioms ambas_quietas
#print axioms impuesto
#print axioms alta_par
#print axioms alta_impar
end TresPistas
