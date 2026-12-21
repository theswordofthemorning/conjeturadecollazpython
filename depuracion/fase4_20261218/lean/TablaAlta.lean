import Mitad

/-!
  Tabla de nueve filas en la pendiente a/b. false para el resto 1,
  true para el resto 2. En una visita se detiene el recuento de éxitos
  y se acreditan todas sus continuaciones hasta el plazo común.
-/
namespace TablaAlta

variable {a b k : ℕ}

def par (a b : ℕ) : ℕ × ℕ :=
  if a<b then (0,0)
  else if 2*a<3*b then (1,29)
  else if a<2*b then (2,2)
  else if 3*a<8*b then (18,4)
  else if a<3*b then (20,6)
  else if a<4*b then (7,7)
  else if a<6*b then (5,12)
  else if a<8*b then (6,6)
  else (5,5)

def valor (a b : ℕ) (r : Bool) := if r then (par a b).2 else (par a b).1
def exito (a b : ℕ) (r : Bool) := r=true ∧ 2*a<3*b
instance (a b : ℕ) (r : Bool) : Decidable (exito a b r) :=
  inferInstanceAs (Decidable (r=true ∧ 2*a<3*b))

theorem limites (a b : ℕ) (r : Bool) :
    valor a b r ≤ 29 ∧ (b≤a → 1≤valor a b r) ∧ (2*b≤a → 4≤valor a b r) ∧
    (4*b≤a → 5≤valor a b r) := by
  cases r <;> simp only [valor,Bool.false_eq_true,ite_false,ite_true] <;>
    unfold par <;> split_ifs <;> omega

def tabla (q : ℕ) : ℕ × ℕ :=
  if q<6 then (0,0)
  else if q<9 then (1,29)
  else if q<12 then (2,2)
  else if q<16 then (18,4)
  else if q<18 then (20,6)
  else if q<24 then (7,7)
  else if q<36 then (5,12)
  else if q<48 then (6,6)
  else (5,5)

theorem fila {q : ℕ} (h : ∀ i : ℕ, q<i ↔ 6*a<i*b) : par a b=tabla q := by
  unfold tabla
  simp only [h 6,h 9,h 12,h 16,h 18,h 24,h 36,h 48]
  simp only [show (6*a<6*b)=(a<b) by apply propext;omega,
      show (6*a<9*b)=(2*a<3*b) by apply propext;omega,
      show (6*a<12*b)=(a<2*b) by apply propext;omega,
      show (6*a<16*b)=(3*a<8*b) by apply propext;omega,
      show (6*a<18*b)=(a<3*b) by apply propext;omega,
      show (6*a<24*b)=(a<4*b) by apply propext;omega,
      show (6*a<36*b)=(a<6*b) by apply propext;omega,
      show (6*a<48*b)=(a<8*b) by apply propext;omega]
  rfl

def revisa (q : ℕ) : Bool :=
  let actual := tabla (q/3)
  let parHijo := tabla (q/6)
  let imparHijo := tabla (q/2)
  decide (2*actual.1 ≤ parHijo.2+imparHijo.2 ∧
    (27≤q → 2*actual.2 ≤ parHijo.1+imparHijo.2))

set_option maxHeartbeats 3000000 in
theorem finita : (List.range 288).all revisa=true := by decide +kernel

theorem tope (q : ℕ) (h : 48≤q) : tabla q=(5,5) := by
  unfold tabla
  split_ifs <;> first | omega | rfl

theorem revision (q : ℕ) :
    2*(tabla (q/3)).1 ≤ (tabla (q/6)).2+(tabla (q/2)).2 ∧
    (27≤q → 2*(tabla (q/3)).2 ≤ (tabla (q/6)).1+(tabla (q/2)).2) := by
  by_cases h : q<288
  · exact of_decide_eq_true (List.all_eq_true.mp finita q (List.mem_range.mpr h))
  rw [tope (q/3) (by omega),tope (q/6) (by omega),tope (q/2) (by omega)]
  omega

theorem paso (hb : 0<b) (r : Bool) (h : ¬exito a b r) :
    2*valor a b r ≤ valor a (2*b) (!r) + valor (3*a) (2*b) true := by
  let q := 18*a/b
  have rel (i : ℕ) : q<i ↔ 18*a<i*b := Nat.div_lt_iff_lt_mul hb
  have origen : par a b=tabla (q/3) := by
    apply fila
    intro i
    rw [Nat.div_lt_iff_lt_mul (by decide : 0<3),rel,mul_right_comm i 3 b]
    omega
  have parHijo : par a (2*b)=tabla (q/6) := by
    apply fila
    intro i
    rw [Nat.div_lt_iff_lt_mul (by decide : 0<6),rel,mul_right_comm i 6 b,mul_left_comm i 2 b]
    omega
  have imparHijo : par (3*a) (2*b)=tabla (q/2) := by
    apply fila
    intro i
    rw [Nat.div_lt_iff_lt_mul (by decide : 0<2),rel,mul_assoc]
    rw [←mul_assoc]
    omega
  have g := revision q
  unfold valor
  rw [origen,parHijo,imparHijo]
  cases r with
  | false => exact g.1
  | true =>
    apply g.2
    by_contra hx
    have := (rel 27).mp (show q<27 by omega)
    exact h ⟨rfl,by omega⟩

def visitas : ℕ → ℕ → ℕ → Bool → ℕ
  | 0,a,b,r => if a<b then 0 else if exito a b r then 1 else 0
  | k+1,a,b,r => if a<b then 0 else if exito a b r then 2^(k+1) else
    visitas k a (2*b) (!r) + visitas k (3*a) (2*b) true

def altas : ℕ → ℕ → ℕ → ℕ
  | 0,a,b => if a<b then 0 else 1
  | k+1,a,b => if a<b then 0 else altas k a (2*b) + altas k (3*a) (2*b)

theorem carga (k a b : ℕ) (hb : 0<b) (r : Bool) :
    valor a b r*2^k ≤ 29*(visitas k a b r + altas k a b) := by
  have ht := (limites a b r).1
  induction k generalizing a b r with
  | zero =>
    by_cases h : a<b
    · have h0 : valor a b r=0 := by simp [valor,par,h]
      rw [h0,zero_mul]
      omega
    · rw [altas,ite_eq_right h,pow_zero,mul_one]
      omega
  | succ k ih =>
    by_cases h : a<b
    · have h0 : valor a b r=0 := by simp [valor,par,h]
      rw [h0,zero_mul]
      omega
    rw [visitas,altas,ite_eq_right h,ite_eq_right h]
    by_cases he : exito a b r
    · rw [ite_eq_left he]
      exact le_trans (Nat.mul_le_mul_right _ ht) (Nat.mul_le_mul_left _ (by omega))
    rw [ite_eq_right he]
    have h1 := ih a (2*b) (by omega) (!r) (limites _ _ _).1
    have h2 := ih (3*a) (2*b) (by omega) true (limites _ _ _).1
    have e := Nat.mul_le_mul_right (2^k) (paso hb r he)
    rw [add_mul,mul_assoc] at e
    rw [pow_succ,mul_comm (2^k),←mul_assoc,mul_comm (valor a b r) 2,mul_assoc]
    omega

#print axioms paso
#print axioms carga
end TablaAlta
