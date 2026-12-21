import Regresos

/- Contar las ramas por pesos. El parámetro adicional m deja bits
   libres después de la parte recorrida de la palabra. -/
namespace Regresos
open Salidas Reinicios Finset
open scoped Classical

def arbol (d : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,j,w => if 2^j < 3^w*2^d j then 1 else 0
  | k+1,j,w => if 2^j < 3^w*2^d j then
      arbol d k (j+1) w + arbol d k (j+1) (w+1) else 0

def Sigue (d : ℕ → ℕ) (k j w x : ℕ) : Prop :=
  ∀ i≤k, 2^(j+i) < 3^(w+peso i x)*2^d (j+i)

theorem inicio (d : ℕ → ℕ) (k j w x : ℕ) :
    Sigue d (k+1) j w x ↔ 2^j < 3^w*2^d j ∧ Sigue d k (j+1) (w+x%2) (T x) := by
  have e (i : ℕ) : w+peso (i+1) x=w+x%2+peso i (T x) := by rw [peso];omega
  constructor
  · intro h
    refine ⟨by simpa [peso] using h 0 (by omega),?_⟩
    intro i hi
    rw [←e,show j+1+i=j+(i+1) by omega]
    exact h _ (by omega)
  · rintro ⟨h,g⟩ i hi
    cases i with
    | zero => simpa [peso] using h
    | succ i =>
      rw [e,show j+(i+1)=j+1+i by omega]
      exact g _ (by omega)

theorem partir (f : ℕ → ℕ) (N : ℕ) :
    ∑ i∈range (2*N), f i =
    (∑ i∈range N, f (2*i+0)) + ∑ i∈range N, f (2*i+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)=2*N+1+1 by omega,sum_range_succ,sum_range_succ,ih,
        sum_range_succ,sum_range_succ,add_zero]
    omega

theorem leer (d : ℕ → ℕ) (k j w a b m : ℕ) (hb : b%2=1) :
    (∑ i∈range (2^(k+m)), if Sigue d k j w (a+b*i) then 1 else 0) =
    arbol d k j w * 2^m := by
  induction k generalizing j w a b with
  | zero =>
    simp [arbol,Sigue,peso]
  | succ k ih =>
    rw [show k+1+m=k+m+1 by omega,pow_succ',partir,arbol]
    by_cases h : 2^j < 3^w*2^d j
    · rw [ite_eq_left h,add_mul]
      have paso (e : ℕ) :
          (∑ i∈range (2^(k+m)), if Sigue d (k+1) j w (a+b*(2*i+e)) then 1 else 0)
          = arbol d k (j+1) (w+(a+b*e)%2) * 2^m := by
        let c := 3^((a+b*e)%2)*b
        have hc : c%2=1 := by unfold c;rw [Nat.mul_mod,hb];norm_num [Nat.pow_mod]
        rw [←ih (j+1) (w+(a+b*e)%2) (T (a+b*e)) c hc]
        apply sum_congr rfl
        intro i _
        obtain ⟨hp,ht⟩ := bit (a+b*e) 0 (b*i)
        simp only [pow_zero,one_mul] at hp ht
        have hs : a+b*(2*i+e)=a+b*e+2*(b*i) := by ring
        unfold c
        rw [hs,inicio,hp,ht,←mul_assoc (3^_)]
        simp [h]
      rw [paso 0,paso 1]
      simp only [mul_zero,add_zero,mul_one]
      rcases show a%2=0 ∨ a%2=1 by omega with he|he
      · rw [he,show (a+b)%2=1 by omega,add_zero]
      · rw [he,show (a+b)%2=0 by omega,add_zero,add_comm]
    · simp [inicio,h]

noncomputable def vivos (h k : ℕ) (d : ℕ → ℕ) :=
  (range (2^h)).filter (fun x => ∀ i≤k, ¬Cruza d x i)

theorem recuento {h k : ℕ} (hk : k≤h) (d : ℕ → ℕ) :
    (vivos h k d).card = arbol d k 0 0 * 2^(h-k) := by
  have g := leer d k 0 0 0 1 (h-k) rfl
  simp only [Nat.add_sub_of_le hk,one_mul,zero_add,Sigue] at g
  rw [←g,← sum_filter]
  simp [vivos,Cruza,not_le]

theorem buenas (h : ℕ) (d : ℕ → ℕ) :
    (pendientes h d).card=arbol d h 0 0 := by
  simpa [pendientes,vivos] using recuento (le_refl h) d

#print axioms leer
#print axioms buenas
end Regresos
