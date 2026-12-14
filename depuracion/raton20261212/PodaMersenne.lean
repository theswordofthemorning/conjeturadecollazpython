/- Corte necesario y suficiente para coincidencias simultáneas con pesos prescritos. -/
import CompararAlturas

namespace PodaM
open Salidas TresUnos PruebaM

def Apto (r p q x y : Nat) : Prop :=
  iterar r x=iterar r y ∧ p+peso r x=q+peso r y

def filtro (r p q x y : Nat) : Bool :=
  p≤q+r && 3^p*y < 3^q*(x+2^(r-(q-p)))

def candidatos : Nat → Nat → Nat → Nat → Nat → List Nat
  | 0,p,q,x,y => if p==q && x==y then [0] else []
  | r+1,p,q,x,y =>
    if filtro (r+1) p q x y && filtro (r+1) q p y x then
      let izq := candidatos r (p+x%2) (q+y%2) (T x) (T y)
      let u := x+3^p
      let v := y+3^q
      let der := candidatos r (p+u%2) (q+v%2) (T u) (T v)
      izq.map (2*·) ++ der.map (fun t => 2*t+1)
    else []

theorem intervalo (r x : Nat) :
    3^(peso r x)*x ≤ 2^r*iterar r x ∧
    2^r*iterar r x < 3^(peso r x)*(x+2^(r-peso r x)) := by
  induction r generalizing x with
  | zero => simp [peso,iterar]
  | succ r ih =>
    obtain ⟨h1,h2⟩ := ih (T x)
    have hl := peso_le r (T x)
    rw [iterar,peso,Nat.pow_succ',Nat.mul_assoc]
    by_cases he : x%2=0
    · have hx : 2*T x=x := by unfold T; rw [if_pos he]; omega
      rw [he,Nat.add_zero, show r+1-peso r (T x)=r-peso r (T x)+1 by omega, Nat.pow_succ']
      have ha := Nat.mul_le_mul_left 2 h1
      have hb := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0<2)
      rw [Nat.mul_left_comm, hx] at ha
      rw [Nat.mul_left_comm 2 (3^_), Nat.mul_add 2, hx] at hb
      exact ⟨ha,hb⟩
    have hx : 2*T x=3*x+1 := by unfold T; rw [if_neg he]; omega
    rw [show x%2=1 by omega, Nat.pow_succ 3, Nat.add_sub_add_right, Nat.mul_assoc, Nat.mul_assoc]
    have ha := Nat.mul_le_mul_left 2 h1
    have hb := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0<2)
    rw [Nat.mul_left_comm, hx] at ha
    rw [Nat.mul_left_comm 2 (3^_), Nat.mul_add 2, hx] at hb
    constructor
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) ha
    apply Nat.lt_of_lt_of_le hb
    apply Nat.mul_le_mul_left
    have hp : 0<2^(r-peso r (T x)) := Nat.pow_pos (by decide)
    omega


theorem Apto.inv {r p q x y : Nat} (h : Apto r p q x y) : Apto r q p y x :=
  ⟨h.1.symm,h.2.symm⟩

theorem necesario {r p q x y : Nat} (h : Apto r p q x y) : filtro r p q x y=true := by
  have hv := peso_le r y
  obtain ⟨he,hp⟩ := h
  simp only [filtro,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by omega,?_⟩
  have hu := (intervalo r x).2
  rw [he] at hu
  have hb := Nat.lt_of_le_of_lt (intervalo r y).1 hu
  have hc : 2^(r-peso r x) ≤ 2^(r-(q-p)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd := Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_lt_of_le hb (Nat.mul_le_mul_left _ (Nat.add_le_add_left hc x)))
    (Nat.pow_pos (by decide : 0<3) (n:=p))
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,hp,
      Nat.add_comm p,Nat.add_comm q, Nat.pow_add, Nat.pow_add,
      Nat.mul_assoc,Nat.mul_assoc] at hd
  exact Nat.lt_of_mul_lt_mul_left hd

theorem liberar (r p q x y t : Nat) :
    filtro r p q (x+3^p*t) (y+3^q*t)=filtro r p q x y := by
  simp only [filtro,Nat.mul_add]
  rw [Nat.mul_left_comm (3^p) (3^q),Nat.add_right_comm (3^q*x)]
  simp only [Nat.add_lt_add_iff_right]

theorem mitad (p x t : Nat) :
    T (x+3^p*(2*t))=T x+3^(p+x%2)*t := by
  rw [Nat.mul_left_comm (3^p),Nat.pow_add]
  unfold T
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
  · rw [h,Nat.pow_zero,Nat.mul_one]; split <;> split <;> omega
  rw [h,Nat.pow_one,Nat.mul_right_comm (3^p) 3]
  split <;> split <;> omega

theorem partir (r p q x y t : Nat) :
    Apto (r+1) p q (x+3^p*(2*t)) (y+3^q*(2*t)) ↔
    Apto r (p+x%2) (q+y%2) (T x+3^(p+x%2)*t) (T y+3^(q+y%2)*t) := by
  unfold Apto
  rw [iterar,iterar,peso,peso,mitad,mitad]
  have hr (a b : Nat) : (a+3^b*(2*t))%2=a%2 := by rw [Nat.mul_left_comm]; omega
  rw [hr,hr]
  omega


theorem residuo (r t b : Nat) (hb : b<2) :
    (2*t+b)%2^(r+1)=2*(t%2^r)+b := by
  have hl := Nat.mod_lt t (show 0<2^r from Nat.pow_pos (by decide))
  have hs := Nat.mod_add_div t (2^r)
  rw [Nat.pow_succ',show 2*t+b=2*(t%2^r)+b+2*2^r*(t/2^r) by rw [Nat.mul_assoc]; omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem en_pares (t : Nat) (l m : List Nat) :
    2*t ∈ l.map (2*·) ++ m.map (fun u => 2*u+1) ↔ t ∈ l := by
  simp only [List.mem_append,List.mem_map]
  constructor
  · rintro (⟨v,hv,he⟩|⟨v,hv,he⟩)
    · rwa [← show v=t by omega]
    · omega
  intro h
  exact Or.inl ⟨t,h,rfl⟩

theorem en_impares (t : Nat) (l m : List Nat) :
    2*t+1 ∈ l.map (2*·) ++ m.map (fun u => 2*u+1) ↔ t ∈ m := by
  simp only [List.mem_append,List.mem_map]
  constructor
  · rintro (⟨v,hv,he⟩|⟨v,hv,he⟩)
    · omega
    · rwa [← show v=t by omega]
  intro h
  exact Or.inr ⟨t,h,rfl⟩

theorem lista (r p q x y t : Nat) :
    Apto r p q (x+3^p*t) (y+3^q*t) ↔ t%2^r ∈ candidatos r p q x y := by
  induction r generalizing p q x y t with
  | zero =>
    rw [candidatos]
    simp only [Apto,iterar,peso,Nat.add_zero,Nat.pow_zero,Nat.mod_one]
    by_cases h : p=q
    · subst q
      simp
    simp [h]
  | succ r ih =>
    rw [candidatos]
    split
    · rcases (show ∃ k, t=2*k ∨ t=2*k+1 from ⟨t/2,by omega⟩) with ⟨k,h|h⟩
      · rw [h,partir,ih,show (2*k)%2^(r+1)=2*(k%2^r) from residuo r k 0 (by decide)]
        exact (en_pares _ _ _).symm
      · have he (a b : Nat) : a+3^b*(2*k+1)=a+3^b+3^b*(2*k) := by
          rw [Nat.mul_add,Nat.mul_one]; omega
        rw [h,he,he,partir,ih,residuo _ _ _ (by decide)]
        exact (en_impares _ _ _).symm
    · rename_i hn
      simp only [List.not_mem_nil,iff_false]
      intro h
      have h1 := necesario h
      have h2 := necesario h.inv
      rw [liberar] at h1 h2
      exact hn (by rw [h1,h2]; rfl)

#print axioms lista
end PodaM
