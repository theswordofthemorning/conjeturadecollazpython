import FranjaCritica

/- Primera visita bajo el mapa de Siracusa. La desigualdad crítica
   se compara mediante potencias, sin logaritmos aproximados. -/
namespace FranjaCritica

def valuacion (u : ℕ) := (3*u+1).factorization 2
def siracusa (u : ℕ) := (3*u+1)/2^valuacion u

def cuenta : ℕ → ℕ → ℕ
  | 0,_ => 0
  | i+1,u => (if valuacion u=1 then 1 else 0) + cuenta i (siracusa u)

def primera (a i u : ℕ) : Prop :=
  siracusa^[i] u=a ∧ ∀ j < i, siracusa^[j] u ≠ a

variable {x : ℕ → ℕ} {i j k : ℕ}

theorem paso (r : Rama k x) (h : i<k) :
    valuacion (x (i+1))=salto i ∧ siracusa (x (i+1))=x i := by
  have c := r.impar i h.le
  have e : valuacion (x (i+1))=salto i := by
    rw [valuacion,r.enlace i h,Nat.factorization_mul (by positivity) (by omega),
      Nat.prime_two.factorization_pow,Finsupp.add_apply,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ x i),add_zero]
  refine ⟨e,?_⟩
  rw [siracusa,e,r.enlace i h,Nat.mul_div_cancel_left _ (by positivity)]

theorem cadena (r : Rama k x) (h : i≤k) (v : j ≤ i) :
    siracusa^[j] (x i) = x (i-j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (by omega),show i-j=i-(j+1)+1 by omega]
    exact (paso r (i:=i-(j+1)) (by omega)).2

theorem transiciones (r : Rama k x) (h : i≤k) : cuenta i (x i) = unos i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨e,f⟩ := paso r (show i<k by omega)
    rw [cuenta,e,f,ih (by omega),unos,add_comm]

theorem correccion (r : Rama k x) (h : i≤k) :
    3^i*x i ≤ 2^escala i*x 0 ∧
    2^escala i*x 0 ≤ 3^i*x i + i*2^escala i := by
  induction i with
  | zero => simp [escala]
  | succ i ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have e : 3^(i+1)*x (i+1)+3^i = 2^salto i * (3^i*x i) := by
      rw [pow_succ,mul_assoc,←Nat.mul_succ,Nat.succ_eq_add_one,r.enlace i (by omega)]
      ring
    have f : 2^escala (i+1)*x 0 = 2^salto i * (2^escala i * x 0) := by
      rw [avanza,pow_add]
      ring
    have g : (i+1)*2^escala (i+1) = 2^salto i * (i * 2^escala i) + 2^escala (i+1) := by
      rw [avanza,pow_add]
      ring
    have l := Nat.mul_le_mul_left (2^salto i) p
    have d := Nat.mul_le_mul_left (2^salto i) q
    rw [mul_add] at d
    have b : 3^i ≤ 2^escala (i+1) := by
      apply le_trans _ (franja (i+1)).1
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [←e] at l d
    rw [f,g]
    refine ⟨(Nat.le_add_right _ _).trans l,d.trans ?_⟩
    rw [Nat.add_assoc,Nat.add_comm (3^i)]
    exact Nat.add_le_add_left (Nat.add_le_add_left b _) _

theorem alturas (r : Rama k x) (grande : 2*3^k*k < x 0)
    (hi : 0 < i) (h : i≤k) : x 0 < x i ∧ x i < 2*x 0 := by
  obtain ⟨p,q⟩ := correccion r h
  have t := estricta hi
  have l : i*2^escala i < x 0 := by
    apply lt_of_le_of_lt _ grande
    rw [mul_comm]
    exact Nat.mul_le_mul ((franja i).2.le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))) h
  have e := Nat.mul_le_mul_right (x 0) (show 3^i+1 ≤ 2^escala i by omega)
  rw [add_mul,one_mul] at e
  have m := Nat.mul_lt_mul_of_pos_right (franja i).2 (show 0<x 0 by omega)
  rw [mul_comm 2 (3^i),mul_assoc] at m
  exact ⟨(Nat.mul_lt_mul_left (by positivity : 0<3^i)).mp (by omega),
    (Nat.mul_lt_mul_left (by positivity : 0<3^i)).mp (by omega)⟩

theorem visita (r : Rama k x) (grande : 2*3^k*k < x 0) (h : i≤k) :
    primera (x 0) i (x i) := by
  refine ⟨by rw [cadena r h le_rfl,Nat.sub_self],?_⟩
  intro j hj
  rw [cadena r h hj.le]
  exact (alturas r grande (i:=i-j) (by omega) (by omega)).1.ne'

theorem distintos (r : Rama k x) (grande : 2*3^k*k < x 0)
    (hi : i≤k) (hj : j≤k) (a : x i=x j) : i=j := by
  have p := visita r grande hi
  have q := visita r grande hj
  rw [a] at p
  rcases lt_trichotomy i j with e|e|e
  · exact False.elim (q.2 i e p.1)
  · exact e
  · exact False.elim (p.2 j e q.1)

theorem arbitrarios (k : ℕ) :
    ∃ (a : ℕ) (x : ℕ → ℕ), a%2=1 ∧ 2*3^k*k<a ∧ a<2*3^k*(k+1) ∧
    (∀ i, 0 < i → i≤k → a < x i ∧ x i < 2*a ∧ x i%2=1 ∧ primera a i (x i) ∧
      3^i * 2^cuenta i (x i) < 4^i ∧ 4^i < 2 * (3^i * 2^cuenta i (x i))) ∧
    (∀ i≤k, ∀ j≤k, x i=x j → i=j) := by
  obtain ⟨y,e,b⟩ := existe k
  let x := traslado y k k
  have r : Rama k x := mover e k
  have d : x 0 = y 0 + 2*3^k*k := inicio y k k
  have p := e.impar 0 (by omega)
  have t : 2*3^k*k < x 0 := by omega
  refine ⟨x 0,x,r.impar 0 (by omega),t,by rw [mul_add];omega,?_,
    fun _ h _ g => distintos r t h g⟩
  intro i hi h
  obtain ⟨l,u⟩ := alturas r t hi h
  refine ⟨l,u,r.impar i h,visita r t h,?_⟩
  rw [transiciones r h]
  exact umbral hi

end FranjaCritica

#print axioms FranjaCritica.paso
#print axioms FranjaCritica.correccion
#print axioms FranjaCritica.visita
#print axioms FranjaCritica.distintos
#print axioms FranjaCritica.arbitrarios
