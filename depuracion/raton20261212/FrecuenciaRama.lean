/- Una separación lineal entre las cuentas si sólo llega el primer miembro. -/
import CortesRama

namespace FrecuenciaRama
open Salidas Copa TresUnos

theorem chicos : ∀ k : Fin 33, 0<k.val → iterar 70 k.val ∈ [1,2] := by decide +kernel

theorem suelo {x : Nat} (hx : 0<x) (hn : ¬ Llega x) : 32<x := by
  by_cases hh : x<33
  · have he : iterar 70 x ∈ [1,2] := chicos ⟨x,hh⟩ hx
    apply False.elim
    apply hn
    apply (avanza _ 70).mp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with he|he
    · exact ⟨0,he⟩
    rw [he]
    exact ⟨1,by decide⟩
  omega

theorem paso_cinco {x : Nat} (hx : 32<x) :
    2^5*(T x)^5 ≤ 2^(8*(x%2))*x^5 := by
  rw [← Nat.mul_pow]
  by_cases hp : x%2=0
  · have he : 2*T x=x := by unfold T; rw [if_pos hp]; omega
    simp [he,hp]
  have hu : 32*(2*T x)≤97*x := by unfold T; rw [if_neg hp]; omega
  have hl := Nat.pow_le_pow_left hu 5
  rw [Nat.mul_pow,Nat.mul_pow 97] at hl
  rw [show x%2=1 by omega,Nat.mul_one]
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hl (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide))) (by decide : 0<32^5)

theorem producto {x : Nat} (hx : 0<x) (hn : ¬ Llega x) (h : Nat) :
    0<iterar h x ∧ 2^(5*h)*(iterar h x)^5 ≤ 2^(8*peso h x)*x^5 := by
  induction h generalizing x with
  | zero => simpa only [iterar,peso,Nat.mul_zero,Nat.pow_zero] using And.intro hx (Nat.le_refl (1*x^5))
  | succ h ih =>
    have hs := suelo hx hn
    have hp : 0<T x := by unfold T; split <;> omega
    have hu := ih hp (fun ht => hn ((un_paso x).mp ht))
    refine ⟨hu.1,?_⟩
    rw [peso,iterar,Nat.mul_succ,Nat.mul_add 8,Nat.pow_add,Nat.pow_add]
    have he := Nat.mul_le_mul_left (2^5) hu.2
    rw [Nat.mul_left_comm (2^5) (2^(8*_)), ← Nat.mul_assoc, Nat.mul_comm (2^5) (2^(5*h))] at he
    rw [Nat.mul_assoc (2^(8*_))]
    exact Nat.le_trans he (Nat.mul_le_mul_left _ (paso_cinco hs))

theorem alto {x : Nat} (hx : 0<x) (hn : ¬ Llega x) (h : Nat) :
    5*h < 8*peso h x+5*(x.log2+1) := by
  obtain ⟨hp,he⟩ := producto hx hn h
  have h1 := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=5) hp)) he
  have h2 := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=x)) (by decide : 5≠0)
  have h3 := Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h2 (Nat.pow_pos (by decide)))
  rw [← Nat.pow_mul,Nat.mul_comm (x.log2+1),← Nat.pow_add] at h3
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h3

theorem cerca {x : Nat} (hx : Llega x) :
    ∃ c, ∀ h, 2*peso h x≤h+c ∧ h≤2*peso h x+c := by
  obtain ⟨k,hk⟩ := hx
  refine ⟨2*k+1,?_⟩
  intro h
  by_cases hl : h<k
  · have := PruebaM.peso_le h x
    omega
  have hs := InicioTernario.peso_suma k (h-k) x
  rw [Nat.add_sub_of_le (by omega : k≤h),hk,(PruebaM.uno _).2] at hs
  have := PruebaM.peso_le k x
  omega


def Margen (x y : Nat) := ∀ b, ∃ h, b≤h ∧ 9*peso h y≤9*peso h x+h
def Ambos (x y : Nat) :=
  ∀ b, ∃ h, b≤h ∧ 9*peso h y≤9*peso h x+h ∧ 9*peso h x≤9*peso h y+h

theorem separacion {x y : Nat} (hx : Llega x) (hy : 0<y) (hn : ¬ Llega y) :
    ∃ c, ∀ h, h+8*peso h x < 8*peso h y+c := by
  obtain ⟨c,hc⟩ := cerca hx
  exact ⟨4*c+5*(y.log2+1),fun h => by have := hc h; have := alto hy hn h; omega⟩

theorem distinguir {x y : Nat} (hx : Llega x) (hy : 0<y) (hn : ¬ Llega y) :
    ∃ b, ∀ h, b≤h → 9*peso h x+h<9*peso h y := by
  obtain ⟨c,hc⟩ := separacion hx hy hn
  exact ⟨9*c,fun h _ => by have := hc h; omega⟩

theorem transferir {x y : Nat} (hx : Llega x) (hy : 0<y) (h : Margen x y) :
    Llega y := by
  by_cases hn : Llega y
  · exact hn
  obtain ⟨b,hb⟩ := distinguir hx hy hn
  obtain ⟨i,hi,he⟩ := h b
  exact False.elim (Nat.not_lt_of_ge he (hb i hi))

theorem dos {x y : Nat} (hx : Llega x) (hy : Llega y) : Ambos x y := by
  obtain ⟨c,hc⟩ := cerca hx
  obtain ⟨d,hd⟩ := cerca hy
  intro b
  let h := b+9*(c+d)
  exact ⟨h,by unfold h; omega,by have := hc h; have := hd h; unfold h at *; omega⟩

theorem Ambos.ida {x y : Nat} (h : Ambos x y) : Margen x y :=
  fun b => by obtain ⟨i,hi,he,_⟩ := h b; exact ⟨i,hi,he⟩

theorem Ambos.vuelta {x y : Nat} (h : Ambos x y) : Margen y x :=
  fun b => by obtain ⟨i,hi,_,he⟩ := h b; exact ⟨i,hi,he⟩

theorem Ambos.equiv {x y : Nat} (h : Ambos x y) (hx : 0<x) (hy : 0<y) :
    Llega x ↔ Llega y :=
  ⟨fun hr => transferir hr hy h.ida,fun hr => transferir hr hx h.vuelta⟩

#print axioms separacion
#print axioms transferir
#print axioms Ambos.equiv
end FrecuenciaRama
