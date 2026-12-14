/- La cuenta de la fila es independiente de la potencia ternaria elegida. -/
import FrecuenciaNucleo

namespace FrecuenciaRama
open Salidas TresUnos PlazoRama PodaM

theorem parte {h i : Nat} (hi : i≤h) (x : Nat) :
    coef h i x*x ≤ 2^h*iterar i x ∧ 2^h*iterar i x < coef h i x*x+3^h := by
  obtain ⟨hl,hu⟩ := PlazoRama.margen i x
  have hb : 3^i*2^(h-i)≤3^h := by
    have hh := Nat.mul_le_mul_left (3^i) (Nat.pow_le_pow_left (by decide : 2≤3) (h-i))
    rwa [← Nat.pow_add,Nat.add_sub_of_le hi] at hh
  have h1 := Nat.mul_le_mul_right (2^(h-i)) hl
  have h2 := Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos (by decide : 0<2) (n:=h-i))
  rw [Nat.mul_right_comm _ x,Nat.mul_right_comm (2^i),← Nat.pow_add,Nat.add_sub_of_le hi] at h1
  rw [Nat.add_mul,Nat.mul_right_comm _ x,Nat.mul_right_comm (2^i),← Nat.pow_add,
      Nat.add_sub_of_le hi] at h2
  exact ⟨h1,Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left hb _)⟩

theorem iguales {h i j x g : Nat} (hi : i≤h) (hj : j≤h) (hc : 3^h≤x)
    (he : iterar i x=iterar j (3^g*x)) :
    i=j ∧ peso i x=g+peso j (3^g*x) := by
  have hl := parte hi x
  have hr := parte hj (3^g*x)
  rw [←he,← Nat.mul_assoc] at hr
  have hh : coef h i x=coef h j (3^g*x)*3^g := by
    rcases Nat.lt_trichotomy (coef h i x) (coef h j (3^g*x)*3^g) with h1|h1|h1
    · have := Nat.mul_le_mul_right x (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
    · exact h1
    have := Nat.mul_le_mul_right x (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this
    omega
  unfold coef at hh
  rw [Nat.mul_right_comm _ _ (3^g),← Nat.pow_add] at hh
  have hij := NucleoPositivo.separar_potencias hh
  rw [hij] at hh
  have ht := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hh
  have hp := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq ht)
  have hq := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq ht.symm)
  omega

theorem fisica_ternaria {h x g : Nat} (hc : 3^h≤x) :
    Cita h x (3^g*x) ↔ Apto h 0 g x (3^g*x) := by
  refine ⟨?_,fun h => cert h⟩
  rintro ⟨i,j,hi,hj,he⟩
  obtain ⟨rfl,_⟩ := iguales hi hj hc he
  have ht := congrArg (iterar (h-i)) he
  rw [← sumar,← sumar,Nat.add_sub_of_le hi] at ht
  exact ⟨ht,by rw [Nat.zero_add]; exact (iguales (Nat.le_refl _) (Nat.le_refl _) hc ht).2⟩

theorem reloj729 {p : Nat} (hp : 1≤p) (k : Nat) :
    Resta729 p k ↔ ¬ Cita (escalaQ k+1) (base p k) (729*base p k) := by
  have ht := Nat.log2_self_le (n:=k+1) (by omega)
  have hu : 3^(escalaQ k)≤2^((k+1).log2) := by
    have hh := Nat.pow_le_pow_left (by decide : 3≤2^2) (escalaQ k)
    rw [← Nat.pow_mul] at hh
    exact Nat.le_trans hh (Nat.pow_le_pow_right (by decide) (by unfold escalaQ; omega))
  have hv := Nat.mul_le_mul_right (6*k+1) (Nat.pow_le_pow_right (by decide : 0<3) hp)
  have hc : 3^(escalaQ k+1)≤base p k := by unfold base; rw [Nat.pow_succ]; omega
  exact not_congr (fisica_ternaria (g:=6) hc).symm

def mira (m u : Nat) : Bool :=
  iterar m u == iterar m (729*u) && peso m u == 6+peso m (729*u)

theorem lee (m u : Nat) : mira m u=true ↔ u%2^m ∈ candidatos m 0 6 0 0 := by
  simp only [mira,Bool.and_eq_true,beq_iff_eq,← lista,Apto,Nat.zero_add,Nat.pow_zero,
    Nat.one_mul,show 3^6=729 by decide]

theorem mitad_base (p k : Nat) : 2*(base p k/2)=base p k := by
  have h : 3^p%2=1 := by rw [Nat.pow_mod]; simp
  have he : 3^p*(6*k+1)%2=1 := by rw [Nat.mul_mod,h,show (6*k+1)%2=1 by omega]
  unfold base
  omega

theorem primer (m p k : Nat) : Apto (m+1) 0 6 (base p k) (729*base p k) ↔
    mira m (base p k/2)=true := by
  have hv := partir m 0 6 0 0 (base p k/2)
  rw [mitad_base] at hv
  simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_add,Nat.zero_mod,Nat.add_zero,
    show T 0=0 by decide,show 3^6=729 by decide] at hv
  simpa only [mira,Bool.and_eq_true,beq_iff_eq,Apto,Nat.zero_add] using hv

theorem periodo (p k m : Nat) :
    (List.range (2^m)).countP (fun i => mira m (base p (k+i)/2)) =
    (List.range (2^m)).countP (mira m) := by
  have ho : 3^(p+1)%2=1 := by rw [Nat.pow_mod]; simp
  conv => rhs; rw [← (afin_impar (base p k/2) m _ ho).countP_eq,List.countP_map]
  apply List.countP_congr
  intro i _
  have he : base p (k+i)/2=base p k/2+3^(p+1)*i := by
    have hv : base p (k+i)=base p k+2*(3^(p+1)*i) := by
      unfold base
      rw [show 6*(k+i)+1=6*k+1+6*i by omega,Nat.mul_add,← Nat.mul_assoc _ 6,
        Nat.pow_succ,Nat.mul_assoc (3^p) 6,Nat.mul_assoc (3^p) 3,Nat.mul_left_comm _ 3,
        Nat.mul_left_comm _ 6]
      omega
    omega
  rw [Function.comp_apply,lee,lee,Nat.mod_mod,he]

#print axioms fisica_ternaria
#print axioms reloj729
#print axioms periodo
end FrecuenciaRama
