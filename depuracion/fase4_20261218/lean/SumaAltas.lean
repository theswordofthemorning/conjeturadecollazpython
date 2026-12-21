import CosteAltas
import PasosFase

/- Cálculo en el núcleo de Lean del coste de las dieciséis primeras
   bandas. Las demás se acotan con la serie telescópica. -/
namespace SumaAltas
open Finset Salidas CuentaRamas PanelAfin BandasPrecio SumaBandas PalabrasAltas
open scoped Classical
variable {m H J B j N A n : ℕ} {s : Finset ℕ}

def suma : ℕ → ℕ
  | 0 => 0
  | n+1 => suma n + 200*2^(32-2*(n+1))*numero (61+(n+1)) 1

def escala := 3721*2^94
def escalaCola := 201*2^16

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem tabla : 2020*(escalaCola*suma 16+5*escala) ≤ escala*escalaCola := by
  decide +kernel

theorem cabeza (alt : Altos) (hm : 2^71≤m) (no : ¬ Menor m H J)
    (hs : ∀ b∈s, 78≤b) (hj : n≤16) (hn : 3^J ∣ N) :
    escala*m*(∑ b ∈ s, casos N (fun t => Serie m b H J 0 n (A+t))) ≤
       suma n*((m+3)^2*N) := by
  induction n with
  | zero =>
    rw [sum_eq_zero]
    · simp
    intro b _
    apply ninguna
    rintro t _ ⟨j,_,_,_⟩
    omega
  | succ n ih =>
    have e :
        (∑ b ∈ s, casos N (fun t => Serie m b H J 0 (n+1) (A+t))) ≤
        (∑ b ∈ s, casos N (fun t => Serie m b H J 0 n (A+t))) +
        (∑ b ∈ s, casos N (fun t => EnBanda m b H J (n+1) (A+t))) := by
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro b _
      apply CuentaRamas.union
      rintro t _ ⟨j,a,c,f⟩
      by_cases g : j=n+1
      · exact Or.inr (g ▸ f)
      · exact Or.inl ⟨j,a,by omega,f⟩
    apply le_trans (Nat.mul_le_mul_left _ e)
    rw [mul_add,suma,add_mul]
    exact Nat.add_le_add (ih (by omega)) (CosteAltas.una alt hm no hs hj hn)

theorem integra {x y : ℕ} (hm : 2^71≤m)
    (a : escala*m*x≤suma 16*((m+3)^2*N)) (c : escalaCola*m*y≤5*((m+3)^2*N)) :
    2000*(x+y)≤m*N := by
  have p : 2000*(m+3)^2 ≤ 2020*m^2 := by
    have l : 4096≤m := by omega
    linarith only [Nat.mul_le_mul_left m l,l]
  have z : 2020*m*(x+y) ≤ (m+3)^2*N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<escala*escalaCola by decide)
    linarith only [Nat.mul_le_mul_left (2020*escalaCola) a,
      Nat.mul_le_mul_left (2020*escala) c,Nat.mul_le_mul_right ((m+3)^2*N) tabla]
  apply Nat.le_of_mul_le_mul_left _ (show 0<2020*m by omega)
  linarith only [z,Nat.mul_le_mul_right N p]

theorem coste (alt : Altos) (hm : 2^71≤m) (no : ¬ Menor m H J)
    (hs : ∀ b∈s, 78≤b ∧ Fase b) (hn : 3^J ∣ N) :
    2000*total m H J N A s ≤ m*N := by
  have e :
      total m H J N A s ≤
      (∑ b ∈ s, casos N (fun t => Serie m b H J 0 16 (A+t))) +
      (∑ b ∈ s, casos N (fun t => Serie m b H J 16 J (A+t))) := by
    unfold total
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro b hb
    apply CuentaRamas.union
    intro t _ g
    obtain ⟨lo,ph⟩ := hs b hb
    obtain ⟨j,a,c,f⟩ := caben alt hm no (by omega) ph g
    by_cases w : j≤16
    · exact Or.inl ⟨j,a,by omega,f⟩
    · exact Or.inr ⟨j,by omega,by omega,f⟩
  apply le_trans (Nat.mul_le_mul_left _ e)
  apply integra hm (cabeza alt hm no (fun b hb => (hs b hb).1) le_rfl hn)
  rw [show escalaCola*m=201*(2^16*m) by unfold escalaCola;ring]
  exact serie (by omega) H J N A 16 J s hn

theorem mayoria (alt : Altos) (hm : 2^71≤m) (hs : ∀ b∈s, 78≤b ∧ Fase b)
    (hn : 3^J ∣ N) (card : m≤1000*#s) (g : #s*N < 2*total m H J N A s) :
    Menor m H J := by
  by_contra no
  linarith only [coste (A:=A) alt hm no hs hn,Nat.mul_le_mul_right N card,g]

end SumaAltas
#print axioms SumaAltas.tabla
#print axioms SumaAltas.coste
#print axioms SumaAltas.mayoria
