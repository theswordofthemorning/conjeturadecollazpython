import Subfamilias
import Relojes
import Transportar

/- Dos paridades impares consecutivas se leen en un solo resto.
   La medida de salida usa tiempo de T, incluso después del 1. -/
namespace DosImpares
open Salidas Reinicios IgualdadIdentitaria Cota Lector Raices Finset
open scoped Classical
variable {x h b i j : ℕ}

def Marca (x j : ℕ) : Prop := iterar j x % 4 = 3
instance (x j : ℕ) : Decidable (Marca x j) := inferInstanceAs (Decidable (iterar j x % 4 = 3))

theorem caracterizacion (x : ℕ) :
    x%4=3 ↔ x%2=1 ∧ T x%2=1 := by
  unfold T
  split <;> omega

theorem reloj_clasico (x j : ℕ) : camino (j+peso j x) x = iterar j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have d : camino (1+x%2) x = T x := by
      rcases Nat.mod_two_eq_zero_or_one x with e|e
      · simp [e,camino,T,IgualdadIdentitaria.paso]
      · rw [e]
        change IgualdadIdentitaria.paso (IgualdadIdentitaria.paso x) = _
        rw [paso_impar e,paso_par (by omega)]
        simp [T,e]
    rw [peso,show j+1+(x%2+peso j (T x))=1+x%2+(j+peso j (T x)) by omega,
        camino_suma,d,ih,iterar]

theorem alto (x j : ℕ) : 2^j*iterar j x ≤ 2^(2*peso j x)*x := by
  induction j generalizing x with
  | zero => simp [peso,iterar]
  | succ j ih =>
    have d : 2*T x ≤ 2^(2*(x%2))*x := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one x with e|e <;> rw [e] <;> simp <;> omega
    rw [iterar,peso,Nat.pow_succ, Nat.mul_add, Nat.add_comm (2*(x%2)),pow_add]
    calc
      _ = 2*(2^j * iterar j (T x)) := by ac_rfl
      _ ≤ 2*(2^(2*peso j (T x))*T x) := Nat.mul_le_mul_left _ (ih _)
      _ = 2^(2*peso j (T x))*(2*T x) := by ac_rfl
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ d

theorem clasico_basta (hp : 0<x) (hx : x<2^(2*b)) (hi : i≤8*b)
    (hj : 6*b≤j) (e : camino i x = 1) : ¬ Marca x j := by
  have a := (Nat.le_mul_of_pos_right (2^j) (Precio.positivo (i:=j) hp)).trans (alto x j)
  have l : j < 2*peso j x+2*b := by
    apply (Nat.pow_lt_pow_iff_right (show 1<(2:ℕ) by decide)).mp
    rw [pow_add]
    exact lt_of_le_of_lt a (Nat.mul_lt_mul_of_pos_left hx (by positivity))
  have t : j+peso j x = i + (j+peso j x-i) := by omega
  unfold Marca
  rw [←reloj_clasico,t,camino_suma,e]
  rcases ciclo_del_uno (j+peso j x-i) with c|c|c <;> rw [c] <;> decide

theorem sin_uno {x : ℕ} (hp : 0 < x) (h : ¬LlegaA1 x) (j : ℕ) :
    4096 ≤ iterar j x := by
  by_contra! e
  have a := intervalo128 (Precio.positivo hp) (e.trans (by decide))
  exact h ((llega_a_1_iff x).mpr (identicos_trans (QuinceMenos.adelante j x)
    ((llega_a_1_iff _).mp a)))

theorem peso_largo (hp : 0<x) (hx : x<2^h) (ha : ¬ LlegaA1 x) (jh : h<j) :
    94*(j-h) < 149*peso j x := by
  let d := j-h
  have hd : 0<d := Nat.sub_pos_of_lt jh
  have a := Cota.techo (h:=j) (x:=x) (fun i _ => sin_uno hp ha i)
  have s : 2^d * 4096^peso j x ≤ 12289^peso j x := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^h by positivity)
    have e : 2^d*4096^peso j x*2^h = 2^j * 4096^peso j x := by
      rw [Nat.mul_right_comm,←pow_add,Nat.sub_add_cancel jh.le]
    rw [e]
    exact (Nat.le_mul_of_pos_right _ (Precio.positivo hp)).trans
      (a.trans (Nat.mul_le_mul_left _ hx.le))
  by_contra! u
  change 149*peso j x ≤ 94*d at u
  have v := Nat.pow_le_pow_left s 149
  rw [mul_pow, ←pow_mul, ←pow_mul, ←pow_mul,Nat.mul_comm d 149, Nat.mul_comm (peso j x) 149] at v
  have hd' := Nat.pow_lt_pow_left Raices.separacion hd.ne'
  rw [mul_pow, ←pow_mul, ←pow_mul, ←pow_mul] at hd'
  have f := Nat.mul_le_mul v
    (Nat.pow_le_pow_left (by decide : 4096≤12289) (94*d-149*peso j x))
  rw [mul_assoc,←pow_add,←pow_add,Nat.add_sub_of_le u] at f
  exact hd'.not_ge f

theorem vecinos (j x : ℕ) :
    2*peso j x + (iterar j x)%2 ≤ j+x%2+#{i ∈ range j | Marca x i} := by
  induction j generalizing x with
  | zero => simp [peso,iterar]
  | succ j ih =>
    have c : #{i ∈ range (j+1) | Marca x i} =
        (if x%4=3 then 1 else 0)+#{i ∈ range j | Marca (T x) i} := by
      have f (l z : ℕ) : #{i ∈ range l | Marca z i} = ∑ i ∈ range l, if Marca z i then 1 else 0 := by
        rw [Finset.sum_boole]; simp
      rw [f,f]
      rw [sum_range_succ',Nat.add_comm]
      rfl
    rw [peso,iterar,c]
    have := ih (T x)
    have := (caracterizacion x).mpr
    split <;> omega

theorem bloque (hp : 0<x) (hx : x<2^(2*b)) (ha : ¬LlegaA1 x) (hb : 0<b) :
    7*b ≤ #{i ∈ Ico (6*b) (64*b) | Marca x i} := by
  have w := peso_largo hp hx ha (show 2*b<64*b by omega)
  have v := vecinos (64*b) x
  have e : (range (64*b)).filter (fun i => Marca x i) ⊆
      range (6*b) ∪ (Ico (6*b) (64*b)).filter (fun i => Marca x i) := by
    intro i hi
    simp only [mem_filter,mem_range,mem_union,mem_Ico] at *
    by_cases hi' : i<6*b
    · exact Or.inl hi'
    · exact Or.inr ⟨⟨by omega,hi.1⟩,hi.2⟩
  have z := (card_le_card e).trans (card_union_le _ _)
  rw [card_range] at z
  omega

#print axioms caracterizacion
#print axioms clasico_basta
#print axioms peso_largo
#print axioms bloque
end DosImpares
