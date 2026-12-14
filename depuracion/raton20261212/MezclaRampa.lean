/- Visitas con no más salidas impares que el mayor durante O^t E^e.
   F actúa en las magnitudes de los enteros negativos. -/
import InicioTernario

namespace MezclaRampa
open Salidas TresUnos InicioTernario
open PuenteFases (F referencia)

theorem dos (i : Nat) : 0 < 2^i := Nat.pow_pos (by decide)
theorem tres (i : Nat) : 0 < 3^i := Nat.pow_pos (by decide)

def altura (n : Nat) : Nat :=
  if n = 3 then 5 else if n ≤ 4 then 2*n else 2*n-2

theorem alturas (n : Nat) (hn : 1 < n) : 4 ≤ altura n ∧ altura n ≤ 2*n := by
  unfold altura; grind

theorem escalon (n : Nat) (hn : 1 < F n) :
    1 < n ∧ (n%2=0 → 4*altura n ≤ 9*altura (F n)) ∧
    (n%2=1 → 3*altura n ≤ 2*altura (F n)) := by
  unfold altura F at *
  grind

theorem peso_ref (k m : Nat) : PuenteFases.peso k m ≤ k := by
  induction k generalizing m with
  | zero => simp [PuenteFases.peso]
  | succ k ih =>
    rw [PuenteFases.peso]
    have := ih (F m)
    omega

theorem potencial (j n : Nat) (hn : 1 < referencia j n) :
    1 < n ∧
    3^(PuenteFases.peso j n) * 4^(j-PuenteFases.peso j n) * altura n ≤
    2^(PuenteFases.peso j n) * 9^(j-PuenteFases.peso j n) * altura (referencia j n) := by
  induction j generalizing n with
  | zero => exact ⟨hn,by simp [PuenteFases.peso,referencia]⟩
  | succ j ih =>
    rw [referencia] at hn
    obtain ⟨hf,h⟩ := ih (F n) hn
    obtain ⟨hp,h0,h1⟩ := escalon n hf
    refine ⟨hp,?_⟩
    have hm := peso_ref j (F n)
    rw [PuenteFases.peso,referencia]
    rcases (show n%2=0 ∨ n%2=1 by omega) with h2|h2
    · have hb := Nat.mul_le_mul_left (3^(PuenteFases.peso j (F n))*4^(j-PuenteFases.peso j (F n))) (h0 h2)
      have ha := Nat.mul_le_mul_left 9 h
      rw [h2,Nat.add_zero, show j+1-PuenteFases.peso j (F n) = j-PuenteFases.peso j (F n)+1 by omega,
          Nat.pow_succ 4, Nat.pow_succ 9]
      grind
    · have hb := Nat.mul_le_mul_left (3^(PuenteFases.peso j (F n))*4^(j-PuenteFases.peso j (F n))) (h1 h2)
      have ha := Nat.mul_le_mul_left 2 h
      rw [h2, show j+1-(PuenteFases.peso j (F n)+1) = j-PuenteFases.peso j (F n) by omega,
          Nat.pow_succ 3, Nat.pow_succ 2]
      grind
theorem nivel {s g z : Nat} (h : 2*(g+z) ≤ s) :
    2^s*9^g*2^z ≤ 3^s*4^g := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  subst s
  have h1 := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) k
  have h2 : 2^z*4^z ≤ 9^z := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hm := Nat.mul_le_mul_left (4^g*9^g) (Nat.mul_le_mul h1 h2)
  rw [Nat.pow_add 2, Nat.pow_add 3, Nat.pow_mul, Nat.pow_mul,
      show (2:Nat)^2=4 by decide, show (3:Nat)^2=9 by decide,
      Nat.pow_add 4,Nat.pow_add 9]
  grind

theorem llega_uno {j b z : Nat} (hb : 0 < b)
    (ht : 2*((j-PuenteFases.peso j b)+z) ≤ PuenteFases.peso j b)
    (hw : referencia j b ≤ 2^z) : referencia j b = 1 := by
  have hp : 0 < referencia j b := by
    clear ht hw
    induction j generalizing b with
    | zero => exact hb
    | succ j ih => exact ih (by unfold F; split <;> omega)
  suffices h : ¬ 1 < referencia j b by omega
  intro h
  obtain ⟨hn,hm⟩ := potencial j b h
  have h1 := Nat.mul_le_mul_left
    (3^(PuenteFases.peso j b)*4^(j-PuenteFases.peso j b)) (alturas b hn).1
  have h2 := Nat.mul_le_mul_left
    (2^(PuenteFases.peso j b)*9^(j-PuenteFases.peso j b))
    (Nat.le_trans (alturas _ h).2 (Nat.mul_le_mul_left 2 hw))
  have h3 := nivel ht
  have h4 := Nat.mul_pos (tres (PuenteFases.peso j b))
    (show 0 < 4^(j-PuenteFases.peso j b) from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm] at h2
  omega

theorem pesos_traslado (j a b c : Nat) (hb : 0 < b)
    (he : a+b=2^j*c) : peso j a = PuenteFases.peso j b := by
  induction j generalizing a b c with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at he
    have hn : T a + F b = 2^j*(3^(b%2)*c) := by
      rw [Nat.mul_left_comm]
      rcases (show b%2=0 ∨ b%2=1 by omega) with h|h <;>
        rw [h] <;> unfold T F <;> simp [h] <;> split <;> omega
    rw [peso,PuenteFases.peso, ih _ _ _ (by unfold F; split <;> omega) hn]
    omega
theorem afin (j x : Nat) :
    3^(peso j x)*(x+1) ≤ 2^j*iterar j x + 2^(peso j x) ∧
    2^j*(iterar j x+1) ≤ 3^(peso j x)*(x+2^(j-peso j x)) := by
  induction j generalizing x with
  | zero => simp [iterar,peso]
  | succ j ih =>
    obtain ⟨hl,hu⟩ := ih (T x)
    have hm := peso_max j (T x)
    rw [peso,iterar, Nat.pow_succ 2 j]
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
    · have hb : 2*T x=x := by unfold T; simp [h]; omega
      have hc := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) (peso j (T x))
      rw [h,Nat.add_zero,show j+1-peso j (T x)=j-peso j (T x)+1 by omega, Nat.pow_succ 2 (j-_)]
      have h2 := congrArg (fun n => 3^(peso j (T x))*n) hb
      rw [Nat.mul_left_comm] at h2
      grind
    · have hb : 2*T x=3*x+1 := by unfold T; simp [h]; omega
      have h1 := Nat.mul_le_mul_left (3^(peso j (T x)))
        (show 1 ≤ 2^(j-peso j (T x)) from dos _)
      rw [h,Nat.pow_succ 3, Nat.pow_succ 2 (peso _ _),
          show j+1-(peso j (T x)+1)=j-peso j (T x) by omega]
      have h2 := congrArg (fun n => 3^(peso j (T x))*n) hb
      rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_left_comm,Nat.mul_one] at h2
      grind

theorem inferior (j x : Nat) : 3^(peso j x)*x ≤ 2^j*iterar j x := by
  have h := (afin j x).1
  have h1 := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) (peso j x)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem impares_pocos {f : Nat} (h : 3^f+1 ≤ 2*2^f) : f ≤ 1 := by
  by_cases h0 : f < 2
  · omega
  have h1 := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) (f-2)
  have h2 : 2^f = 4*2^(f-2) := by
    rw [show 4=2^2 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have h3 : 3^f = 9*3^(f-2) := by
    rw [show 9=3^2 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  omega

theorem final_uno {e z : Nat}
    (h : 2^e*iterar e z+1=3^(peso e z)*(z+1)) :
    peso e z ≤ 1 ∧ (peso e z = 1 → 2 ≤ e) := by
  cases e with
  | zero => simp [peso]
  | succ e =>
    rw [peso,iterar,Nat.pow_succ'] at h
    by_cases hz : z%2=0
    · have a : 2*T z=z := by unfold T; simp [hz]; omega
      have hh := (afin e (T z)).1
      rw [hz,Nat.add_zero] at h
      have hl : peso e (T z) ≤ 1 := by
        apply impares_pocos
        have h2 := congrArg (fun n => 3^(peso e (T z))*n) a
        rw [Nat.mul_left_comm] at h2
        grind
      rw [peso,hz,Nat.add_zero]
      have := peso_max e (T z)
      omega
    · rw [Nat.mul_assoc] at h
      have h1 : 2 ∣ 3^(peso e (T z)+z%2)*(z+1) := Nat.dvd_mul_left_of_dvd (by omega) _
      omega
theorem poco {a b : Nat} (h : 3^a < 2^(a+b)) : a < 2*b := by
  apply Nat.lt_of_not_ge; intro h1
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h1
  subst a
  have h2 := Nat.mul_le_mul (Nat.pow_le_pow_left (show 8 ≤ 9 by decide) b)
    (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) k)
  rw [show 2*b+k+b=3*b+k by omega, Nat.pow_add 2, Nat.pow_add 3,
      Nat.pow_mul, Nat.pow_mul] at h
  exact Nat.not_le_of_lt h h2

theorem cuenta {a b : Nat} (h : 3^a ≤ 2^(a+b)) : a ≤ 2*b := by
  by_cases h0 : a=0
  · omega
  apply Nat.le_of_not_gt
  intro h1
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2*b+1 ≤ a by omega)
  subst a
  rw [show 2*b+1+k+b=3*b+(1+k) by omega, Nat.add_assoc, Nat.pow_add 2, Nat.pow_add 3,
      Nat.pow_mul, Nat.pow_mul] at h
  have ht : 2^(1+k) < 3^(1+k) := by
    rw [Nat.add_comm, Nat.pow_succ, Nat.pow_succ]
    have := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) k
    have := dos k
    omega
  have hu : 8^b*2^(1+k) < 9^b*3^(1+k) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ht (show 0 < 8^b from Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) b))
  exact Nat.not_le_of_lt hu h

theorem precio {s d E e n a : Nat}
    (hn : 0 < n) (ht : 3*e ≤ s+d) (ha : a < 2^(s+d)*n)
    (h1 : 2^s*(3^(s+d)*n) < 2^e*(3^s*(2^(s+d)*n)))
    (h2 : 2^(s+E)*(3^(s+d)*n) ≤ 2^e*(3^s*(a+2^E))) :
    e ≤ s ∧ d+2*E ≤ 2*e := by
  have hd : 3^d < 2^(d+e) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^s*3^s*n)
    rw [Nat.pow_add 3, Nat.pow_add 2] at h1
    rw [Nat.pow_add]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h1
  have he : e ≤ s := by have := poco hd; omega
  have h3 : 2^E*(2^(s-e)*3^d*n) ≤ a+2^E := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (dos e) (tres s))
    rw [Nat.pow_add 2,Nat.pow_add 3] at h2
    have hs : 2^s = 2^e*2^(s-e) := by rw [← Nat.pow_add,Nat.add_sub_of_le he]
    rw [hs] at h2
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h2
  have hp : 2 ≤ 2^(s-e)*3^d*n := by
    by_cases h : e=s ∧ d=0
    · obtain ⟨rfl,rfl⟩ := h
      have : e=0 := by omega
      subst e
      simp at hd
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ hn)
    have h4 := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) d
    apply Nat.le_trans _ (Nat.mul_le_mul_left (2^(s-e)) h4)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ s-e+d by omega)
  have h4 := Nat.mul_le_mul_left (2^E) hp
  have h5 : 2^E ≤ a := by omega
  have h6 : 2^E*(2^(s-e)*2^d*n) < 2* (2^(s+d)*n) := by
    have hw := Nat.mul_le_mul_left (2^E) (Nat.mul_le_mul_right n
      (Nat.mul_le_mul_left (2^(s-e)) (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) d)))
    omega
  have hE : E ≤ e := by
    rw [← Nat.pow_add, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_assoc, ← Nat.pow_succ'] at h6
    have := Nat.lt_of_mul_lt_mul_right h6
    apply Nat.le_of_not_gt; intro h
    exact Nat.not_le_of_lt this (Nat.pow_le_pow_right (by decide) (by omega))
  have h7 : 2^(s-e)*3^d*n ≤ 2^(s+d-E)*n := by
    have hw : 2^(s+d)*n = 2^E*(2^(s+d-E)*n) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    rw [hw] at ha
    apply Nat.le_of_not_gt
    intro h
    have hx := Nat.mul_le_mul_left (2^E) (show 2^(s+d-E)*n+1 ≤ 2^(s-e)*3^d*n by omega)
    rw [Nat.mul_add, Nat.mul_one] at hx
    omega
  have h8 := Nat.le_of_mul_le_mul_right h7 hn
  rw [show s+d-E=s-e+(d+(e-E)) by omega, Nat.pow_add 2 (s-e)] at h8
  have := cuenta (Nat.le_of_mul_le_mul_left h8 (dos _))
  omega
theorem precio_visita {s d E e n a : Nat}
    (hn : 0 < n) (ht : 3*e ≤ s+d) (ha : a+1 < 2^(s+d)*n)
    (hw : peso (s+E) a = s)
    (hy : 2^e*iterar (s+E) a+1=3^(s+d)*n) :
    e ≤ s ∧ d+2*E ≤ 2*e := by
  have h0 := (afin (s+E) a).2
  rw [hw, Nat.add_sub_cancel_left] at h0
  have h2 : 2^(s+E)*(3^(s+d)*n) ≤ 2^e*(3^s*(a+2^E)) := by
    rw [← hy]
    apply Nat.le_trans _ (Nat.mul_le_mul_left (2^e) h0)
    rw [Nat.mul_left_comm (2^e)]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_add, Nat.mul_one]
    have := dos e
    omega
  refine precio hn ht (by omega) ?_ h2
  apply Nat.lt_of_mul_lt_mul_left (a:=2^E)
  rw [Nat.pow_add, Nat.mul_comm (2^s) (2^E), Nat.mul_assoc] at h2
  apply Nat.lt_of_le_of_lt h2
  rw [Nat.mul_left_comm (2^E),Nat.mul_left_comm (2^E)]
  apply Nat.mul_lt_mul_of_pos_left _ (dos e)
  apply Nat.mul_lt_mul_of_pos_left _ (tres s)
  have h3 := Nat.mul_lt_mul_of_pos_left ha (dos E)
  have h4 := Nat.le_mul_of_pos_left a (dos E)
  rw [Nat.mul_add, Nat.mul_one] at h3
  omega

theorem corte {e z C : Nat} (h : 2^e*iterar e z+1=3^(peso e z)*C) :
    z < C ∧ C ≤ z+2^(e-peso e z) := by
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^(peso e z))
    have := inferior e z
    omega
  · apply Nat.le_of_mul_le_mul_left _ (tres (peso e z))
    have h0 := (afin e z).2
    rw [Nat.mul_add, Nat.mul_one] at h0
    have := dos e
    omega

theorem origen {h b : Nat} (hw : referencia h b = 1) :
    b ≤ 2^(h-PuenteFases.peso h b) := by
  induction h generalizing b with
  | zero => simpa [referencia] using (show b ≤ 1 by exact Nat.le_of_eq hw)
  | succ h ih =>
    rw [referencia] at hw
    have h1 := ih hw
    rw [PuenteFases.peso]
    rcases (show b%2=0 ∨ b%2=1 by omega) with h0|h0
    · have hm := peso_ref h (F b)
      rw [h0, Nat.add_zero (PuenteFases.peso h (F b)), show h+1-PuenteFases.peso h (F b)=h-PuenteFases.peso h (F b)+1 by omega, Nat.pow_succ]
      have : b = 2*F b := by unfold F; simp [h0]; omega
      omega
    · rw [h0, Nat.add_sub_add_right]
      have : b ≤ F b := by unfold F; simp [h0]; omega
      omega
theorem empalme {h d e n a : Nat}
    (ht : 2*((h-peso h a)+(e-peso e (iterar h a))) ≤ peso h a)
    (hy : 2^e*iterar e (iterar h a)+1=
      3^(peso e (iterar h a))*(3^(peso h a)*(3^d*n))) :
    (peso e (iterar h a) ≤ 1 ∧ (peso e (iterar h a) = 1 → 2 ≤ e)) ∧
    ∃ b, 0 < b ∧ b ≤ 2^(h-peso h a) ∧ a+b=2^h*(3^d*n) := by
  obtain ⟨hz,hz'⟩ := corte hy
  have hl : a < 2^h*(3^d*n) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^(peso h a))
    rw [Nat.mul_left_comm _ (2^h)]
    exact Nat.lt_of_le_of_lt (inferior h a) (Nat.mul_lt_mul_of_pos_left hz (dos h))
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hl)
  have hb0 : 0 < b := by omega
  have hw := PuenteFases.traslado h a b (3^d*n) hb0 hb.symm
  have hp := pesos_traslado h a b (3^d*n) hb0 hb.symm
  rw [← hp] at hw
  have h1 : referencia h b = 1 := by
    rw [hp] at ht
    exact llega_uno hb0 ht (by omega)
  rw [h1] at hw
  rw [← hw] at hy
  have h2 := origen h1
  rw [← hp] at h2
  exact ⟨final_uno hy,b,hb0,h2,hb.symm⟩

def Opciones (a u j t e : Nat) : Prop :=
  (2*(a+1)=u ∧ j+1=t+e) ∨ (4*(a+1)=3*u ∧ j+2=t+e) ∨ (a+2=u ∧ j=t+e)

theorem tres_opciones {h d e n a : Nat}
    (hd : d+2*(h+e-peso (h+e) a) ≤ 2*e)
    (ha : a+1 < 2^(peso (h+e) a+d)*n)
    (hf : peso e (iterar h a) ≤ 1 ∧ (peso e (iterar h a)=1 → 2 ≤ e))
    (hb : ∃ b, 0 < b ∧ b ≤ 2^(h-peso h a) ∧ a+b=2^h*(3^d*n)) :
    2 ≤ e ∧ Opciones a (2^(peso (h+e) a+d)*n) (h+e) (peso (h+e) a+d) e := by
  obtain ⟨b,hb0,hb1,hb2⟩ := hb
  rw [peso_suma] at hd ha ⊢
  have hm := peso_max h a
  have hm' := peso_max e (iterar h a)
  by_cases h0 : h=peso h a
  · rw [show h-peso h a=0 by omega, Nat.pow_zero] at hb1
    have : b=1 := by omega
    subst b
    rw [← h0] at ha ⊢
    rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with hd0|hd0|hd0 <;> subst d
    · simp only [Nat.pow_zero, Nat.one_mul] at hb2
      have : peso e (iterar h a)=1 := by
        apply Decidable.byContradiction; intro h'
        simp only [show peso e (iterar h a)=0 by omega, Nat.add_zero,Nat.add_zero] at ha
        omega
      refine ⟨hf.2 this, Or.inl ⟨?_,by omega⟩⟩
      rw [this,Nat.add_zero,Nat.pow_succ',Nat.mul_assoc,hb2]
    · have : peso e (iterar h a)=1 := by omega
      refine ⟨hf.2 this, Or.inr (Or.inl ⟨?_,by omega⟩)⟩
      rw [this,Nat.pow_succ',Nat.pow_succ',hb2,Nat.pow_one]
      grind
    · rw [show peso e (iterar h a)=1 by omega, Nat.add_assoc h,
        Nat.pow_add 2 h] at ha
      rw [show 3^2=9 by decide] at hb2
      rw [show 2^(1+2)=8 by decide] at ha
      grind
  · have hl : h-peso h a=1 := by omega
    rw [hl,Nat.pow_one] at hb1
    have hf1 : peso e (iterar h a)=1 := by omega
    have hd0 : d=0 := by omega
    subst d
    rw [Nat.pow_zero,Nat.one_mul] at hb2
    rw [show peso h a+peso e (iterar h a)+0=h by omega] at ha ⊢
    exact ⟨hf.2 hf1,Or.inr (Or.inr ⟨by omega,rfl⟩)⟩
/-- Sólo se presupone la ecuación del blanco. El reloj del visitante es libre. -/
theorem visitantes {t e n a j : Nat} (hn : 0 < n) (ht : 3*e ≤ t)
    (ha : a+1 < 2^t*n) (hs : peso j a ≤ t)
    (hy : 2^e * iterar j a + 1 = 3^t*n) :
    2 ≤ e ∧ Opciones a (2^t*n) j t e := by
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le (peso_max j a)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hs
  have hw : peso (peso j a + E) a = peso j a := by rw [← hE]
  have hp := precio_visita hn (show 3*e ≤ peso j a+d by omega)
    (show a+1 < 2^(peso j a+d)*n by rw [← hd]; exact ha) hw (by rw [← hE,← hd]; exact hy)
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le (show e ≤ j by omega)
  have hh' : j=h+e := by omega
  have he : h+e-peso (h+e) a=E := by rw [← hh']; omega
  have hq : t=peso (h+e) a+d := by rw [← hh']; exact hd
  rw [hh'] at hy ⊢
  rw [hq] at ha hy ⊢
  rw [sumar,peso_suma,Nat.add_comm (peso h a),Nat.add_assoc,Nat.pow_add,
      Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc] at hy
  suffices hr : 2*((h-peso h a)+(e-peso e (iterar h a))) ≤ peso h a by
    obtain ⟨hf,hb⟩ := empalme hr hy
    exact tres_opciones (by omega) ha hf hb
  have hm := peso_max e (iterar h a)
  have hm' := peso_max h a
  rw [peso_suma] at he hq
  omega

#print axioms visitantes
end MezclaRampa
