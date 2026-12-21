import PalabrasAltas

/- Intervalo de impares de cada banda, redondeado a un número
   entero de bloques de 2^(61+j) impares. -/
namespace CosteAltas
open Finset Salidas CuentaRamas PrimeraAfin PanelAfin BandasPrecio SumaBandas
open PalabrasAltas
open scoped Classical
variable {m H J B j N A M K r i k n : ℕ} {s : Finset ℕ}

theorem union_finita (n : ℕ) (F : ℕ → ℕ → Prop) :
    casos N (fun t => ∃ i<n, F i t) ≤ ∑ i ∈ range n, casos N (F i) := by
  induction n with
  | zero => simp [casos,lista]
  | succ n ih =>
    rw [sum_range_succ]
    apply le_trans _ (Nat.add_le_add_right ih (casos N (F n)))
    apply CuentaRamas.union
    rintro t _ ⟨i,hi,h⟩
    by_cases a : i=n
    · exact Or.inr (a ▸ h)
    exact Or.inl ⟨i,by omega,h⟩

def inicio (M : ℕ) := (61*M+64)/128
def bloques (m : ℕ) := 3*m/2^68+1

theorem largo (hm : 2^71≤m) : 2^69*bloques m ≤ 25*m/4 := by
  unfold bloques
  omega

theorem cabe (u : r%2=1) (v : Entre m r j) :
    ∃ i<2^(61+j)*bloques m, r=2*(inicio (2^j*m)+i)+1 := by
  have w : 3*(2^j*m) < 128*(2^(61+j)*bloques m) := by
    have a : 3*m<2^68*bloques m := by unfold bloques;omega
    have c := Nat.mul_lt_mul_of_pos_left a (show 0<2^j by positivity)
    rw [pow_add 2 61 j]
    linarith only [c]
  refine ⟨r/2-inicio (2^j*m),?_,?_⟩ <;> unfold inicio <;> unfold Entre at v <;> omega

theorem punto (hm : 3≤m) (H J N A M i : ℕ) (s : Finset ℕ) (hn : 3^J ∣ N) :
    3721*M^2*(∑ b ∈ s, casos N (fun t => Marca m b H J (2*(inicio M+i)+1) (A+t))) ≤
    4096*((m+3)^2*N) := by
  let K := inicio M+i
  have e : 61*M≤64*(2*K+3) := by unfold K inicio;omega
  have g : 61*M≤64*(2*K+5) := by omega
  have d : 3721*M^2≤4096*((2*K+3)*(2*K+5)) := by
    linarith only [Nat.mul_le_mul e g]
  apply le_trans (Nat.mul_le_mul_right _ d)
  rw [mul_assoc 4096]
  exact Nat.mul_le_mul_left _ (sola H J K N A hm s hn)

theorem filtro (alt : Altos) (hm : 2^71≤m) (no : ¬ Menor m H J)
    (hs : ∀ b∈s, 78≤b) (hj : j≤16) (hn : 3^J ∣ N) :
    3721*(2^j*m)^2*(∑ b ∈ s, casos N (fun t => EnBanda m b H J j (A+t))) ≤
      4096*((m+3)^2*N)*(numero (61+j) 1*bloques m) := by
  let M := 2^j*m
  let K := inicio M
  let n := 2^(61+j)*bloques m
  let R (i : ℕ) := 2*(K+i)+1
  let Q (i : ℕ) := Sigue (61+j) 1 (T (R i))
  let C (b i t : ℕ) := Q i ∧ Marca m b H J (R i) (A+t)
  have z :
      (∑ b ∈ s, casos N (fun t => EnBanda m b H J j (A+t))) ≤
      ∑ b ∈ s, ∑ i ∈ range n, casos N (C b i) := by
    apply sum_le_sum
    intro b hb
    apply le_trans _ (union_finita n (C b))
    apply incluir
    rintro t _ ⟨r,u,v,w⟩
    obtain ⟨i,hi,e⟩ := cabe u v
    refine ⟨i,hi,?_⟩
    change r=R i at e
    have g := vive alt hm no (hs b hb) hj u v.2 w
    rw [e] at g w
    exact ⟨g,w⟩
  rw [sum_comm] at z
  apply le_trans (Nat.mul_le_mul_left _ z)
  rw [←impar (61+j) K (bloques m),mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases e : Q i
  · change _ ≤ _*(if Q i then 1 else 0)
    rw [ite_eq_left e,mul_one]
    apply le_trans _ (punto (by omega : 3≤m) H J N A M i s hn)
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro b _
    apply incluir
    exact fun _ _ h => h.2
  · rw [sum_eq_zero]
    · simp
    intro b _
    exact ninguna (fun _ _ h => e h.1)

theorem una (alt : Altos) (hm : 2^71≤m) (no : ¬ Menor m H J)
    (hs : ∀ b∈s, 78≤b) (hj : j≤16) (hn : 3^J ∣ N) :
    3721*2^94*m*(∑ b ∈ s, casos N (fun t => EnBanda m b H J j (A+t))) ≤
      200*2^(32-2*j)*numero (61+j) 1*((m+3)^2*N) := by
  have z := filtro (A:=A) alt hm no hs hj hn
  have a : 2^71*bloques m≤25*m := by have u := largo hm; omega
  have c := Nat.mul_le_mul_right (2^(32-2*j)) a
  let Y := (m+3)^2*N
  have u := Nat.mul_le_mul_left (2^62*2^(32-2*j)) z
  have b := Nat.mul_le_mul_right (8*Y*numero (61+j) 1) c
  rw [mul_pow,←pow_mul, mul_comm j 2] at u
  have e : 2^94=2^62*2^(32-2*j)*2^(2*j) := by
    rw [←pow_add,←pow_add,show 62+(32-2*j)+2*j=94 by omega]
  rw [e]
  apply Nat.le_of_mul_le_mul_left _ (show 0<m by omega)
  unfold Y at b
  linarith only [b,u]

end CosteAltas
#print axioms CosteAltas.filtro
#print axioms CosteAltas.una
