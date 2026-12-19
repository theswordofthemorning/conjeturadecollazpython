import FilaLibre

/-!
  Para cada h se pueden descartar conjuntamente todos los fallos del
  perfil con x < 2^(2^(h+1)). El coste permite sumar sobre pendientes
  y traslaciones hasta 2^h, además de cambiar de variable.
-/
namespace Escalas
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power RelojesLibres Ritmo
open scoped Classical
noncomputable section
variable {a b c d u x y h k H i j : ℕ} {S : Finset ℕ}

def tope (h : ℕ) := (2:ℕ)^(h+1)
def exito (h x : ℕ) := Limpio h x ∧ Despejado (120*h) x
def fija1 : ℝ := 14901^2*10002*15
def fija2 : ℝ := 14901*5000000000*10002/(1-tasa)
def fija := 8*fija1+4*fija2

theorem fija_pos : 0<fija := by
  have hv : 0<1-tasa := sub_pos.mpr parametros.2.2.2.2.1
  unfold fija fija1 fija2
  positivity

theorem tarifa_limpio (h : ℕ) (hs : ∀ x ∈ S, x < 2^tope h ∧ ¬Limpio h x) :
    harm S ≤ 8*fija1*(1/16)^h := by
  have hh : (1:ℝ) ≤ tope h := by
    rw [tope,Nat.cast_pow,Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  have hf : 14900*(tope h:ℝ)+1 ≤ 14901*tope h := by linarith
  have hg : (tope h:ℝ)+14 ≤ tope h*15 := by linarith
  refine (sucios hs).trans ?_
  calc
    _ ≤ (14901*(tope h:ℝ))*(14901*tope h)*10002*
        ((tope h*15)*(1/(2:ℝ)^(16*h))) := by gcongr
    _ = 8*fija1*(1/8192)^h := by
      rw [tope,Nat.cast_pow,Nat.cast_ofNat,pow_succ,pow_mul,fija1,
        show (1:ℝ)/8192=2^3/2^16 by norm_num,div_pow,pow_right_comm 2 3]
      ring
    _ ≤ _ := by
      unfold fija1
      gcongr
      norm_num

theorem tarifa_despejado (hh : 0<h)
    (hs : ∀ x ∈ S, x < 2^tope h ∧ Limpio h x ∧ ¬Despejado (120*h) x) :
    harm S ≤ 4*fija2*(1/16)^h := by
  have hi : (h:ℝ)+1 ≤ tope h := by exact_mod_cast (show h+1≤tope h from (Nat.lt_two_pow_self (n:=h+1)).le)
  have hh' : (1:ℝ) ≤ tope h := by linarith only [hi,Nat.cast_nonneg (α:=ℝ) h]
  have hf : 14900*(tope h:ℝ)+1 ≤ 14901*tope h := by linarith
  have hg : limite h (tope h)+1 ≤ 5000000000*tope h := by
    have hr : radio h (tope h) ≤ tope h := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [sq]
      gcongr
    unfold limite
    linarith only [hi,hh',hr]
  have ht := parametros.2.2.2.1
  have hv : 0<1-tasa := sub_pos.mpr parametros.2.2.2.2.1
  have hu : tasa^(120*h) ≤ (1/64)^h := by
    have he : tasa^60 ≤ 1/8 := by linarith only [parametros.2.2.2.2.2.2]
    rw [pow_mul,show 120=60*2 by decide,pow_mul,show (1:ℝ)/64=(1/8)^2 by norm_num]
    gcongr
  refine (turbios (by omega : 14≤120*h) hs).trans ?_
  calc
    _ ≤ (14901*(tope h:ℝ))*(5000000000*tope h)*10002*((1/64)^h/(1-tasa)) := by
      have := limite_pos h (tope h)
      gcongr
    _ = _ := by
      rw [tope,Nat.cast_pow,Nat.cast_ofNat,pow_succ,fija2,
        show (1:ℝ)/16=2^2*(1/64) by norm_num,mul_pow,pow_right_comm 2 2]
      ring

theorem censura (hh : 0<h) (hs : ∀ x ∈ S, x < 2^tope h ∧ ¬exito h x) :
    harm S ≤ fija*(1/16)^h := by
  rw [harm_parts S (Limpio h),add_comm,fija,add_mul]
  refine add_le_add (tarifa_limpio h ?_) (tarifa_despejado hh ?_)
  · intro x hx
    obtain ⟨hy,hn⟩ := mem_filter.mp hx
    exact ⟨(hs _ hy).1,hn⟩
  intro x hx
  obtain ⟨hy,hn⟩ := mem_filter.mp hx
  exact ⟨(hs _ hy).1,hn,fun he => (hs _ hy).2 ⟨hn,he⟩⟩

end
#print axioms tarifa_limpio
#print axioms tarifa_despejado
#print axioms censura
end Escalas
