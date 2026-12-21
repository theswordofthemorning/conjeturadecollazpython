import Reinicios

/- Sólo usa el atajo de Salidas. Se separan el resto ternario
   (a significa resto 1) y el entero x que da los bits de paridad. -/
namespace GiroMinimo
open Salidas Reinicios

def criba : Nat → Nat → Nat → Bool → Bool → Nat → Bool
  | 0,_,_,_,_,_ => true
  | k+1,j,w,a,p,x =>
    let i := x%2
    let exige := p || decide (w ≤ 4961*j/7863+1)
    !(i==0 && (decide (w < 4961*(j+1)/7863+1) || (a && exige))) &&
      criba k (j+1) (w+i) (i==0 && !a) (!a && exige) (T x)

theorem periodo (k j w : Nat) (a p : Bool) (x b : Nat) :
    criba k j w a p (x+2^k*b) = criba k j w a p x := by
  induction k generalizing j w a p x b with
  | zero => rfl
  | succ k ih =>
    rw [criba,criba,(bit x k b).1,(bit x k b).2,ih]

theorem resto (k j w : Nat) (a p : Bool) (x : Nat) :
    criba k j w a p (x%2^k) = criba k j w a p x := by
  have u:=periodo k j w a p (x%2^k) (x/2^k)
  rw [Nat.mod_add_div] at u
  exact u.symm

theorem inverso (k : Nat) : ∃ b : Nat, 3*b=1+2^k*(2^k*2) := by
  induction k with
  | zero => exact ⟨1,rfl⟩
  | succ k ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨4*b-1,?_⟩
    rw [Nat.pow_succ',Nat.mul_assoc 2 (2^k) 2,
        Nat.mul_assoc 2 (2^k),Nat.mul_left_comm (2^k) 2]
    omega

theorem resuelve (k a z : Nat) :
    ∃ u < 2^k, (3^a*u) % 2^k = z % 2^k := by
  obtain ⟨b,h⟩ := inverso k
  have v : (3^a*b^a) % 2^k = 1 % 2^k := by
    rw [←Nat.mul_pow,h,Nat.pow_mod,Nat.add_mul_mod_self_left,
        ←Nat.pow_mod,Nat.one_pow]
  refine ⟨(b^a*z)%2^k,Nat.mod_lt _ (Nat.pow_pos (by decide)),?_⟩
  rw [Nat.mul_mod, Nat.mod_mod,←Nat.mul_mod,←Nat.mul_assoc,Nat.mul_mod,v,
      ←Nat.mul_mod,Nat.one_mul]

def base (r t : Nat) := r+589824*t
def viva (r k t : Nat) : Bool :=
  criba k 16 (peso 16 r) (iterar 16 r % 3 == 1) false (iterar 16 (base r t))

theorem entrada (r t : Nat) :
    iterar 16 (base r t) = iterar 16 r+3^(peso 16 r+2)*t ∧
      peso 16 (base r t) = peso 16 r := by
  have h:=alzar 16 r (9*t)
  rw [←Nat.mul_assoc (2^16),show 2^16*9=589824 by decide,←Nat.mul_assoc (3^peso 16 r)] at h
  rw [Nat.pow_add]
  exact h

theorem giro (r k : Nat) :
    ∃ u < 2^k, ∀ t, viva r k t =
      criba k 16 (peso 16 r) (iterar 16 r % 3 == 1) false
        (3^(peso 16 r+2)*((u+t)%2^k)) := by
  obtain ⟨u,hu,he⟩ := resuelve k (peso 16 r+2) (iterar 16 r)
  refine ⟨u,hu,fun t => ?_⟩
  unfold viva
  rw [(entrada r t).1]
  have h : (3^(peso 16 r+2)*((u+t)%2^k))%2^k =
      (iterar 16 r+3^(peso 16 r+2)*t)%2^k := by
    rw [Nat.mul_mod, Nat.mod_mod,←Nat.mul_mod,Nat.mul_add,Nat.add_mod,he,←Nat.add_mod]
  rw [←resto k 16 _ _ _ (3^(peso 16 r+2)*_),h,resto]

/- Nada de lo anterior identifica automáticamente al representante
   más pequeño. El siguiente resultado se usa en cada fila registrada. -/
theorem piso (j x : Nat) : 3^peso j x*x ≤ 2^j*iterar j x := by
  induction j generalizing x with
  | zero => simp [iterar,peso]
  | succ j ih =>
    have c : 3^(x%2)*x ≤ 2*T x := by
      rcases Nat.mod_two_eq_zero_or_one x with p|p <;> simp [T,p] <;> omega
    rw [peso,Nat.pow_add,Nat.mul_comm (3^(x%2)),Nat.mul_assoc,iterar,Nat.pow_succ']
    refine Nat.le_trans (Nat.mul_le_mul_left _ c) ?_
    rw [Nat.mul_left_comm, Nat.mul_assoc 2]
    exact Nat.mul_le_mul_left 2 (ih _)

theorem eleva {j x : Nat} (h : iterar j x < x) (q : Nat) :
    iterar j (x+2^j*q) < x+2^j*q := by
  have d : 3^peso j x < 2^j := Nat.lt_of_mul_lt_mul_right
      (Nat.lt_of_le_of_lt (piso j x) (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))))
  rw [(alzar j x q).1]
  have p:=Nat.mul_le_mul_right q (Nat.le_of_lt d)
  omega

def primero (x : Nat) : Nat → Nat → Bool
  | 0,y => decide (y<x)
  | j+1,y => decide (x≤y) && primero x j (T y)

theorem significado {x j y : Nat} (h : primero x j y = true) :
    iterar j y < x ∧ ∀ i<j, x ≤ iterar i y := by
  induction j generalizing y with
  | zero => exact ⟨of_decide_eq_true h,fun i hi => by omega⟩
  | succ j ih =>
    rw [primero,Bool.and_eq_true,decide_eq_true_eq] at h
    have r:=ih h.2
    refine ⟨r.1,?_⟩
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i => exact r.2 i (by omega)

def pasa (fila : Nat × Nat × Nat) : Bool :=
  let x:=base fila.1 fila.2.1
  let j:=fila.2.2
  decide (389 < j ∧ j ≤ 688) && primero x j x

theorem salida {r t j : Nat} (h : pasa (r,t,j) = true) :
    389 < j ∧ j ≤ 688 ∧ (∀ i<j, base r t ≤ iterar i (base r t)) ∧
    ∀ q, iterar j (base r (t+2^(j-16)*q)) < base r (t+2^(j-16)*q) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hi,hj⟩ : 389 < j ∧ j ≤ 688 := of_decide_eq_true a
  obtain ⟨d,pre⟩ := significado (x:=base r t) (j:=j) (y:=base r t) b
  refine ⟨hi,hj,pre,fun q => ?_⟩
  have e : base r (t+2^(j-16)*q) = base r t+2^j*(9*q) := by
    have s : 589824 * 2^(j-16) = 2^j*9 := by
      rw [show 589824=2^16*9 by decide,Nat.mul_right_comm,←Nat.pow_add,Nat.add_sub_of_le (by omega)]
    rw [base,base,Nat.mul_add,Nat.add_assoc,←Nat.mul_assoc 589824,s,Nat.mul_assoc]
  rw [e]
  exact eleva d _


/- Una sola lectura para el último sitio permitido y el siguiente. -/
def borde : Nat → Nat → Nat → Bool → Bool → Nat → Bool
  | 0,j,w,a,p,x => !criba 1 j w a p x
  | k+1,j,w,a,p,x =>
    let i := x%2
    let exige := p || decide (w ≤ 4961*j/7863+1)
    !(i==0 && (decide (w < 4961*(j+1)/7863+1) || (a && exige))) &&
      borde k (j+1) (w+i) (i==0 && !a) (!a && exige) (T x)

theorem bordes {k j w : Nat} {a p : Bool} {x : Nat}
    (h : borde k j w a p x = true) :
    criba k j w a p x = true ∧ criba (k+1) j w a p x = false := by
  induction k generalizing j w a p x with
  | zero => exact ⟨rfl,by simpa only [borde,Bool.not_eq_true'] using h⟩
  | succ k ih =>
    rw [borde,Bool.and_eq_true] at h
    have b := ih h.2
    constructor
    · rw [criba,h.1,b.1]
      rfl
    · rw [criba,h.1,b.2]
      rfl

def completa (f : Nat × Nat × Nat × Nat) : Bool :=
  let (r,t,j,i) := f
  pasa (r,t,j) && decide (389<i ∧ i≤j) &&
    borde (i-17) 16 (peso 16 r) (iterar 16 r % 3 == 1) false (iterar 16 (base r t))

theorem viva_periodica (r k t q : Nat) : viva r k (t+2^k*q) = viva r k t := by
  unfold viva
  rw [(entrada r _).1,(entrada r t).1,Nat.mul_add,Nat.mul_left_comm _ (2^k),
    ←Nat.add_assoc,periodo]

theorem garantia {r t j i : Nat} (h : completa (r,t,j,i) = true) :
    389 < i ∧ i≤j ∧ j ≤ 688 ∧
    (∀ q, viva r (i-17) (t+2^(i-16)*q) = true ∧
      viva r (i-16) (t+2^(i-16)*q) = false) ∧
    (∀ l<j, base r t ≤ iterar l (base r t)) ∧
    ∀ q, iterar j (base r (t+2^(j-16)*q)) < base r (t+2^(j-16)*q) := by
  simp only [completa,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,hi,hj⟩,hb⟩ := h
  obtain ⟨_,hm,ha,hd⟩ := salida hp
  have c := bordes hb
  rw [show i-17+1=i-16 by omega] at c
  refine ⟨hi,hj,hm,?_,ha,hd⟩
  intro q
  rw [viva_periodica r (i-16), show 2^(i-16)*q = 2^(i-17)*(2*q) by
    rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-17).succ=i-16 by omega],viva_periodica]
  exact c

#print axioms garantia

#print axioms giro
#print axioms salida
end GiroMinimo
