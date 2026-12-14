/- Cotas para el tamaño de cualquier prolongación antes y después de leer h bits. -/
import UnBitRama
namespace FrecuenciaRama
open Salidas TresUnos Copa

def valor (x c w h i : Nat) := iterar i (x+2^h*(c*w))+1
def bits (x c w h i : Nat) := (valor x c w h i).log2

theorem escala35 (s : Nat) : (3^s)^5 ≤ 2^(8*s) := by
  rw [←Nat.pow_mul,Nat.mul_comm s, Nat.pow_mul,Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem escala39 (s : Nat) : 2^(39*s) ≤ (3^s)^25 := by
  rw [←Nat.pow_mul,Nat.mul_comm s, Nat.pow_mul,Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem prefijo {x c w h i : Nat} (hc : 0<c) (hw : 0<w) (hi : i≤h) :
    25*(h-i+w.log2)+39*peso i x ≤ 25*(bits x c w h i+1) ∧
    5*bits x c w h i ≤ 5*(h-i+w.log2+1)+8*(peso i x+coste x c) := by
  have ht : valor x c w h i=vecino i x c (2^(h-i)*w)+1 := by
    unfold valor vecino
    rw [Nat.mul_left_comm c,Nat.mul_left_comm (2^i) (2^(h-i)),←Nat.mul_assoc (2^(h-i)),←Nat.pow_add,
      Nat.sub_add_cancel hi]
  obtain ⟨hl,hu⟩ := banda_vecino hc (Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=h-i)) hw) x i
  rw [←ht] at hl hu
  have hz : 0<valor x c w h i := by unfold valor; omega
  have hm : 3^(peso i x)*2^(h-i+w.log2) ≤ 2^(bits x c w h i+1) := by
    rw [Nat.pow_add _ (h-i)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hw))))
      (Nat.le_trans hl (Nat.le_of_lt (Nat.lt_log2_self (n:=valor x c w h i))))
  have hn : 2^(bits x c w h i)≤3^(peso i x+coste x c)*2^(h-i+w.log2+1) := by
    rw [Nat.add_assoc (h-i),Nat.pow_add _ (h-i)]
    exact Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt hz)) (Nat.le_trans hu (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_log2_self (n:=w))))))
  have h1 := Nat.pow_le_pow_left hm 25
  have h2 := Nat.pow_le_pow_left hn 5
  rw [Nat.mul_pow] at h1 h2
  have h3 := Nat.le_trans (Nat.mul_le_mul_right _ (escala39 _)) h1
  have h4 := Nat.le_trans h2 (Nat.mul_le_mul_right _ (escala35 _))
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add] at h3 h4
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h3
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h4
  omega

theorem despues {x c w h i : Nat} (hi : h≤i) :
    bits x c w h h ≤ bits x c w h i+(i-h)+1 ∧
    5*bits x c w h i ≤ 5*(bits x c w h h+1)+3*(i-h) := by
  have ht : iterar (i-h) (iterar h (x+2^h*(c*w)))+1=valor x c w h i := by
    rw [←sumar,Nat.add_sub_of_le hi]; rfl
  obtain ⟨hl,hu⟩ := PruebaM.envolvente (Nat.le_refl (i-h)) (iterar h (x+2^h*(c*w)))
  rw [ht] at hl hu
  have hv (j : Nat) : 2^(bits x c w h j) ≤ valor x c w h j ∧
      valor x c w h j ≤ 2^(bits x c w h j+1) :=
    ⟨Nat.log2_self_le (by unfold valor; omega), Nat.le_of_lt Nat.lt_log2_self⟩
  have h1 := Nat.le_trans (hv h).1 (Nat.le_trans hl (Nat.mul_le_mul_left _ (hv i).2))
  have h2 := Nat.le_trans (Nat.mul_le_mul_left _ (hv i).1)
    (Nat.le_trans hu (Nat.mul_le_mul_left _ (hv h).2))
  rw [←Nat.pow_add] at h1 h2
  have h3 := Nat.pow_le_pow_left h2 5
  rw [Nat.mul_pow] at h3
  have h4 := Nat.le_trans h3 (Nat.mul_le_mul_right _ (escala35 _))
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add] at h4
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h1
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h4
  omega

theorem corredor {x c : Nat} (hc : 0<c) (hx : Llega x) :
    ∃ K, ∀ n w, 0<w →
    (bits x c w (40*n) (40*n) ≤ w.log2+32*n+K) ∧
    (w.log2+33*n ≤ bits x c w (40*n) (30*n)+K) ∧
    (∀ j, 30*n≤j → j≤44*n → 5*bits x c w (40*n) j ≤ 5*w.log2+172*n+K) := by
  obtain ⟨u,hu⟩ := cerca hx
  refine ⟨10*(coste x c+u+2),?_⟩
  intro n w hw
  have := prefijo (x:=x) hc hw (Nat.le_refl (40*n))
  have := hu (40*n)
  have := prefijo (x:=x) hc hw (by omega : 30*n≤40*n)
  have := hu (30*n)
  refine ⟨by omega,by omega,?_⟩
  intro j hj hk
  rcases Nat.le_total j (40*n) with hi|hi
  · have := prefijo (x:=x) hc hw hi
    have := hu j
    omega
  have := despues (x:=x) (c:=c) (w:=w) hi
  omega

theorem alto_siempre {x c : Nat} (hc : 0<c) (hx : 0<x) (hn : ¬ Llega x) :
    ∃ K, ∀ n w i, 0<w → i≤44*n → w.log2+35*n ≤ bits x c w (40*n) i+K := by
  refine ⟨x.log2+4,?_⟩
  intro n w i hw hi
  rcases Nat.le_total i (40*n) with hj|hj
  · have := prefijo (x:=x) hc hw hj
    have := alto hx hn i
    omega
  have := prefijo (x:=x) hc hw (Nat.le_refl (40*n))
  have := alto hx hn (40*n)
  have := despues (x:=x) (c:=c) (w:=w) hj
  omega

#print axioms prefijo
#print axioms despues
#print axioms corredor
#print axioms alto_siempre
end FrecuenciaRama
