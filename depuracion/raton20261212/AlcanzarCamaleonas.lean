/- Testigos de los cinco regímenes del máximo. -/
import TechoCamaleonas
namespace Camaleonas

def Ruta (s t : Estado) (q e r : Nat) :=
  ∃ w : Palabra, fin s w=t ∧ w.count true=q ∧ w.count false=e ∧ coste s w=r

theorem pegar {s t u : Estado} {a b c d f h : Nat}
    (x : Ruta s t a b c) (y : Ruta t u d f h) :
    Ruta s u (a+d) (b+f) (c+h) := by
  obtain ⟨w,hw,hq,he,hc⟩ := x
  obtain ⟨v,hv,hr,hf,hk⟩ := y
  obtain ⟨hi,hj⟩ := anexar w v s
  exact ⟨w++v,by rw [hj,hw,hv],by rw [List.count_append,hq,hr],
    by rw [List.count_append,he,hf],by rw [hi,hw,hc,hk]⟩

theorem repetir {s : Estado} {q e r : Nat} (h : Ruta s s q e r) (k : Nat) :
    Ruta s s (k*q) (k*e) (k*r) := by
  induction k with
  | zero => exact ⟨[],rfl,by simp,by simp,by simp [coste]⟩
  | succ k ih => simpa only [Nat.succ_mul] using pegar ih h

theorem ruta10 (k : Nat) : Ruta 1 1 k k k := by
  have h : Ruta 1 1 1 1 1 := ⟨[true,false],by decide +kernel⟩
  simpa using repetir h k

theorem ruta90 (k : Nat) : Ruta 1 1 (9*k) k (2*k) := by
  have h : Ruta 1 1 9 1 2 :=
    ⟨[true,true,true,true,true,true,true,true,true,false],by decide +kernel⟩
  simpa [Nat.mul_comm] using repetir h k

theorem empieza (r : Nat) : Ruta 0 26 (5+r) 0 1 := by
  have h : Ruta 0 26 5 0 1 := ⟨[true,true,true,true,true],by decide +kernel⟩
  have a : Ruta 26 26 1 0 0 := ⟨[true],by decide +kernel⟩
  simpa using pegar h (repetir a r)

theorem separa (r : Nat) : Ruta 0 1 (5+r) 1 2 := by
  have h : Ruta 26 1 0 1 1 := ⟨[false],by decide +kernel⟩
  exact pegar (empieza r) h

def Admite (q e m : Nat) :=
  ∃ w : Palabra, w.count true=q ∧ w.count false=e ∧ m≤R w

theorem suficiente_ruta {q e r m : Nat} {s : Estado} (h : Ruta 0 s q e r) (hr : m≤r) :
    Admite q e m := by
  obtain ⟨w,_,hq,he,hc⟩ := h
  exact ⟨w,hq,he,by rw [R,hc]; exact hr⟩

theorem agregar_bits {q e m : Nat} (h : Admite q e m) (p f : Nat) :
    Admite (q+p) (e+f) m := by
  obtain ⟨w,hq,he,hm⟩ := h
  let v := List.replicate p true ++ List.replicate f false
  refine ⟨w++v,by simp [v,hq,List.count_replicate],by simp [v,he,List.count_replicate],?_⟩
  unfold R at hm ⊢
  rw [(anexar _ _ _).1]
  omega

theorem desde_cero {q e : Nat} (h : q<e) : Admite q e ((2*q+e+2)/3) := by
  let a := (e-q-1)/3
  let r := (e-q-1)%3
  have hc : Ruta 0 1 0 1 1 := ⟨[false],by decide +kernel⟩
  have hz : Ruta 1 1 0 3 1 := ⟨[false,false,false],by decide +kernel⟩
  have ht := pegar (pegar hc (ruta10 q)) (repetir hz a)
  have hb := agregar_bits (suficiente_ruta ht (Nat.le_refl _)) 0 r
  unfold a r at hb
  simp only [Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero] at hb
  rwa [show 1+q+(e-q-1)/3*3+(e-q-1)%3=e by omega,
    show 1+q+(e-q-1)/3=(2*q+e+2)/3 by omega] at hb

theorem alternar {q e : Nat} (he : 0<e) (h : e≤q) : Admite q e e := by
  have hc : Ruta 0 1 0 1 1 := ⟨[false],by decide +kernel⟩
  have h₁ := pegar hc (ruta10 (e-1))
  have h₂ := agregar_bits (suficiente_ruta h₁ (Nat.le_refl _)) (q-(e-1)) 0
  rw [Nat.zero_add,show 1+(e-1)=e by omega, show e-1+(q-(e-1))=q by omega] at h₂
  exact h₂

theorem intermedio {q e : Nat} (he : 0<e) (h : e+4≤q) : Admite q e (e+1) := by
  have h₁ := pegar (separa (q-e-4)) (ruta10 (e-1))
  rw [show 5+(q-e-4)+(e-1)=q by omega,show 1+(e-1)=e by omega,
      show 2+(e-1)=e+1 by omega] at h₁
  exact suficiente_ruta h₁ (Nat.le_refl _)

theorem alto {q e : Nat} (he : 0<e) (h : e+9≤q) :
    Admite q e (min (2*e+1) ((q+7*e+7)/8)) := by
  let a := min (e-1) ((q-e-9)/8)
  let b := e-1-a
  let r := q-e-9-8*a
  have hf : Ruta 1 2 5 0 1 := ⟨[true,true,true,true,true],by decide +kernel⟩
  have hc := pegar (pegar (pegar (separa r) (ruta90 a)) (ruta10 b)) hf
  rw [show 5+r+9*a+b+5=q by unfold r b a; omega,
      show 1+a+b+0=e by unfold b a; omega] at hc
  apply suficiente_ruta hc
  unfold b a
  omega

theorem alcanzar (q e : Nat) : Admite q e (techo q e) := by
  unfold techo
  by_cases h : e=0
  · subst e
    cases q with
    | zero => exact ⟨[],by decide,by decide,Nat.le_refl _⟩
    | succ q =>
      have h₁ : Admite 1 0 1 := ⟨[true],by decide,by decide,Nat.le_refl _⟩
      simpa [Nat.add_comm] using agregar_bits h₁ q 0
  rw [if_neg h]
  by_cases hl : q<e
  · rw [if_pos (by omega : q≤e)]
    exact desde_cero hl
  by_cases hb : q≤e+3
  · have ht : (if q≤e then (2*q+e+2)/3 else if q≤e+3 then e else
        min (2*e+1) ((q+7*e+7)/8)) = e := by split <;> omega
    rw [ht]
    exact alternar (by omega) (by omega)
  rw [if_neg (by omega : ¬q≤e),if_neg hb]
  by_cases hd : q<e+9
  · rw [show min (2*e+1) ((q+7*e+7)/8)=e+1 by omega]
    exact intermedio (by omega) (by omega)
  exact alto (by omega) (by omega)

theorem testigo (q e : Nat) :
    ∃ w : Palabra, w.count true=q ∧ w.count false=e ∧ R w=techo q e := by
  obtain ⟨w,hq,he,hr⟩ := alcanzar q e
  have h := maximo w
  rw [hq,he] at h
  exact ⟨w,hq,he,by omega⟩

#print axioms alcanzar
#print axioms testigo
end Camaleonas
