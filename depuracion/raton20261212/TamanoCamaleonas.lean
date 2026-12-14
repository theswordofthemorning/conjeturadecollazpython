/- Una estimación con el número de tramos variable, a lo largo de un prefijo simple. -/
import ProductoImpares
namespace Camaleonas
open Salidas TresUnos CambiosFantasma

def impares : Nat → Nat → List Nat
  | 0,_ => []
  | j+1,x => if x%2=1 then x::impares j (T x) else impares j (T x)

theorem cuantos (j x : Nat) : (impares j x).length=peso j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [impares,peso]
    split
    · rename_i hp; rw [List.length_cons,ih,hp]
    · rw [ih,show x%2=0 by omega,Nat.add_zero]

theorem entrada {x j y : Nat} (h : y ∈ impares j x) :
    y%2=1 ∧ ∃ i, i<j ∧ iterar i x=y := by
  induction j generalizing x with
  | zero => simp [impares] at h
  | succ j ih =>
    have hh : y=x ∧ x%2=1 ∨ y ∈ impares j (T x) := by
      rw [impares] at h
      split at h
      · rcases List.mem_cons.mp h with he|he
        · exact .inl ⟨he,by assumption⟩
        · exact .inr he
      · exact .inr h
    rcases hh with ⟨rfl,hp⟩|ht
    · exact ⟨hp,0,by omega,rfl⟩
    obtain ⟨hp,i,hi,he⟩ := ih ht
    exact ⟨hp,i+1,by omega,he⟩

def Simple (j x : Nat) := ∀ a b, a<b → b<j → iterar a x ≠ iterar b x

theorem sin_repetir {j x : Nat} (hs : Simple j x) : (impares j x).Nodup := by
  induction j generalizing x with
  | zero => simp [impares]
  | succ j ih =>
    have h := ih (x:=T x) fun a b hab hb => hs (a+1) (b+1) (by omega) (by omega)
    rw [impares]
    split
    · refine List.nodup_cons.mpr ⟨?_,h⟩
      intro ht
      obtain ⟨_,i,hi,he⟩ := entrada ht
      exact hs 0 (i+1) (by omega) (by omega) he.symm
    · exact h

theorem identidad (j x : Nat) :
    (2^j*iterar j x)^6*factores 0 (impares j x) =
    (3^peso j x*x)^6*factores 1 (impares j x) := by
  induction j generalizing x with
  | zero => simp [peso,iterar,impares,factores]
  | succ j ih =>
    have ht := ih (T x)
    rw [peso,iterar,impares,Nat.pow_succ' (m:=2) (n:=j),Nat.mul_assoc,Nat.mul_pow]
    by_cases hp : x%2=1
    · have he : 2*T x=3*x+1 := by unfold T; split <;> omega
      rw [if_pos hp,hp,Nat.pow_succ 3, factores, factores, Nat.add_zero]
      calc
        _ = 2^6*((2^j*iterar j (T x))^6*factores 0 (impares j (T x)))*(3*x)^6 := by
          ac_rfl
        _ = _ := by rw [ht,←he]; simp only [Nat.mul_pow]; ac_rfl
    · have he : 2*T x=x := by unfold T; split <;> omega
      rw [if_neg hp,show x%2=0 by omega,Nat.add_zero, Nat.mul_assoc,ht]
      conv => rhs; lhs; arg 1; rhs; rw [←he]
      simp only [Nat.mul_pow]
      ac_rfl

theorem cota_fina {x j k : Nat} (hx : 0<x) (hs : Simple j x)
    (hh : ∀ i, i<j → 2*k≤iterar i x) :
    k*(2^j*iterar j x)^6 ≤ (k+peso j x)*(3^peso j x*x)^6 := by
  have hp : ∀ y ∈ impares j x, y%2=1 ∧ 2*k+1≤y := by
    intro y hy
    obtain ⟨hb,i,hi,he⟩ := entrada hy
    have := hh i hi
    omega
  have hc := armonica (sin_repetir hs) hp
  rw [cuantos] at hc
  have h₀ : ∀ ys : List Nat, (∀ y ∈ ys, 0<y) → 0<factores 0 ys := by
    intro ys
    induction ys with
    | nil => exact fun _ => Nat.lt_of_lt_of_le (by decide : 0<1) (Nat.le_refl 1)
    | cons a as ih =>
      intro ha
      have := ha a (by simp)
      rw [factores]
      exact Nat.mul_pos (Nat.pow_pos (by omega)) (ih (fun b hb => ha b (by simp [hb])))
  apply Nat.le_of_mul_le_mul_right _ (h₀ (impares j x) (by
    intro y hy
    obtain ⟨_,i,_,rfl⟩ := entrada hy
    exact positivo hx i))
  rw [Nat.mul_assoc k,identidad]
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
    Nat.mul_le_mul_left ((3^peso j x*x)^6) hc

theorem por_tramos {x j k : Nat} (hx : 0<x) (hs : Simple j x)
    (hh : ∀ i, i<j → 2*k≤iterar i x) :
    k*(2^j*iterar j x)^6*3^(8*tramos j x) ≤ (k+peso j x)*x^6*3^(7*j+7) := by
  have hp := Nat.mul_le_mul_right (3^(8*tramos j x)) (cota_fina hx hs hh)
  apply Nat.le_trans hp
  have hc := Nat.pow_le_pow_right (by decide : 0<3) (pendiente j x)
  have := Nat.mul_le_mul_left ((k+peso j x)*x^6) hc
  rw [Nat.pow_add,show 6*peso j x=peso j x*6 by omega,Nat.pow_mul 3 (peso j x) 6] at this
  rw [Nat.mul_pow]
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using this

theorem hasta_record {x j : Nat} (h : ∀ i, i<j → iterar j x<iterar i x) : Simple j x := by
  intro a b hab hb he
  have hc : iterar j x=iterar (a+(j-b)) x := by
    conv => lhs; lhs; rw [show j=b+(j-b) by omega]
    rw [sumar,sumar a,he]
  have := h (a+(j-b)) (by omega)
  omega

#print axioms identidad
#print axioms por_tramos
#print axioms hasta_record
end Camaleonas
