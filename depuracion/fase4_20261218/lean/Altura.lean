import Cuatro

/-!
  No hay descenso por debajo de n hasta la reunión elegida.
  Se usa el mapa T y se incluyen ambas puntas de cada intervalo.
-/
namespace SegundaVuelta
open Salidas Cimas

variable {n m x y z i j k s u v q : ℕ}

def Alta (n x j : ℕ) : Prop := ∀ l ≤ j, n ≤ iterar l x

theorem Alta.menor (h : Alta n x j) (e : m≤n) : Alta m x j :=
  fun l hl => e.trans (h l hl)

theorem Alta.sigue (h : Alta n x i) (e : iterar i x=y) (g : Alta n y j) :
    Alta n x (i+j) := by
  intro l hl
  by_cases hi : l≤i
  · exact h l hi
  · obtain ⟨a,rfl⟩ : ∃ a, l=i+a := ⟨l-i,by omega⟩
    rw [sumar,e]
    exact g a (by omega)

theorem mitades (d x : ℕ) : iterar d (2^d*x)=x ∧ Alta x (2^d*x) d := by
  induction d with
  | zero =>
    simp only [pow_zero,one_mul,iterar,true_and]
    intro l hl
    have : l=0 := by omega
    rw [this,iterar]
  | succ d ih =>
    have hg : T (2^(d+1)*x)=2^d*x := paso _ (Or.inl (by rw [pow_succ',mul_assoc]))
    refine ⟨by rw [iterar,hg,ih.1],?_⟩
    intro l hl
    cases l with
    | zero =>
      have he := ih.2 0 (Nat.zero_le _)
      rw [iterar] at he
      rw [iterar,pow_succ',mul_assoc]
      omega
    | succ l =>
      rw [iterar,hg]
      exact ih.2 l (by omega)

theorem cincoAltos (h : x+5=8^k*u) : Alta x x (3*k) := by
  induction k generalizing x u with
  | zero =>
    intro l hl
    rw [show l=0 by omega,iterar]
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    let b := 8^k*u
    change x+5=8*b at h
    have e := vuelta5 _ _ h
    have ini : Alta x x 3 := by
      intro l hl
      rcases (show l=0 ∨ l=1 ∨ l=2 ∨ l=3 by omega) with h0|h1|h2|h3
      · rw [h0,iterar]
      · rw [h1,iterar,paso (12*b-7) (by omega),iterar];omega
      · rw [h2,iterar,paso (12*b-7) (by omega),iterar,paso (18*b-10) (by omega),iterar]
        omega
      · rw [h3];omega
    have sig : iterar 3 x+5=8^k*(9*u) := by rw [e,mul_left_comm (8^k)]
    rw [show 3*(k+1)=3+3*k by omega]
    exact ini.sigue rfl ((ih sig).menor (by omega))

theorem unosAltos (h : x+1=2^s*u) : Alta x x s := by
  induction s generalizing x u with
  | zero =>
    intro l hl
    rw [show l=0 by omega,iterar]
  | succ s ih =>
    rw [pow_succ',mul_assoc] at h
    have t := vuelta1 _ _ h
    have e : T x+1=3*(2^s*u) := t
    have sig : T x+1=2^s*(3*u) := by rw [e,mul_left_comm (2^s)]
    intro l hl
    cases l with
    | zero => rw [iterar]
    | succ l =>
      rw [iterar]
      exact le_trans (show x≤T x by omega) (ih sig l (by omega))

theorem salidaAlta (h : x+5=2*(16*v+13)) :
    iterar 5 x=3*v+2 ∧ Alta (3*v+2) x 5 := by
  have hx : T x=48*v+32 := paso _ (by omega)
  have h1 : T (48*v+32)=24*v+16 := paso _ (by omega)
  have h2 : T (24*v+16)=12*v+8 := paso _ (by omega)
  have h3 : T (12*v+8)=6*v+4 := paso _ (by omega)
  have h4 : T (6*v+4)=3*v+2 := paso _ (by omega)
  constructor
  · simp only [iterar,hx,h1,h2,h3,h4]
  · intro l hl
    rcases (show l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 ∨ l=5 by omega) with hl|hl|hl|hl|hl|hl <;>
      rw [hl] <;> simp only [iterar,hx,h1,h2,h3,h4] <;> omega

theorem umbral (hk : 26≤k) : 64*8^k ≤ 3*9^k := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k _ ih =>
    rw [pow_succ,pow_succ,←mul_assoc,←mul_assoc]
    omega

theorem tolera (hx : 4*n ≤ x) : Alta n x 2 := by
  have ha (y : ℕ) : y≤2*T y+1 := by unfold T; split <;> omega
  have h1 := ha x
  have h2 := ha (T x)
  intro l hl
  rcases (show l=0 ∨ l=1 ∨ l=2 by omega) with e|e|e <;> rw [e] <;> simp only [iterar] <;> omega

theorem recorrido (hk : 26≤k) (hx : x+5=8^k*(2*u)) (h : 2*n≤x)
    (he : 9^k*u=16*v+13) (hv : v+1=2^s*q) :
    iterar (3*k+5) x=3*v+2 ∧ Alta n x ((3*k+5)+(s+2)) := by
  have a := repetir vuelta5 k x (2*u) hx
  rw [mul_left_comm (9^k),he] at a
  obtain ⟨e,h0⟩ := salidaAlta a
  have h1 := Nat.mul_le_mul_right u (umbral hk)
  rw [mul_assoc,mul_assoc 3,he] at h1
  rw [mul_left_comm (8^k)] at hx
  have h4 : 4*n≤3*v+2 := by omega
  have hi : Alta n x (3*k+5) := by
    rw [mul_left_comm (2:ℕ)] at hx
    exact ((cincoAltos hx).menor (show n≤x by omega)).sigue rfl (h0.menor (by omega))
  have hc : iterar (3*k+5) x=3*v+2 := by rw [sumar,e]
  have hu : 3*v+2+1=2^s*(3*q) := by rw [mul_left_comm,←hv];omega
  have hb := unosAltos hu
  have hz := hb s le_rfl
  exact ⟨hc,hi.sigue hc ((hb.menor (by omega)).sigue rfl (tolera (by omega)))⟩

#print axioms umbral
#print axioms recorrido
end SegundaVuelta
