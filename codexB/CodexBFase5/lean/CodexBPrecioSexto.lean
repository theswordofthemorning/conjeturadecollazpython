import CodexBImparesDistintos

/- Codex B · Cota de sexta potencia, sin cortes previos ni base
   de datos. Se puede usar sólo la menor entrada impar del tramo. -/
namespace CodexBPrecioSexto
open Finset Salidas Reinicios CodexBSexta CodexBImparesDistintos
variable {x j m C : ℕ}

theorem sexta (p : 0<x) (d : Distintos x j) (q : 0<m)
    (h : ∀ i<j, iterar i x%2=1 → m≤ iterar i x) :
    base m*(2^j*iterar j x)^6 ≤ (base m+12*peso j x)*(3^peso j x*x)^6 := by
  have f : regular m (sitios x j) := by
    intro z w
    obtain ⟨i,k,rfl,b⟩ := mem.mp w
    exact ⟨h _ k b,b⟩
  have e := telescopio q f
  rw [tamanio d] at e
  let a := ∏ z∈sitios x j,base z
  let b := ∏ z∈sitios x j,(base z+12)
  have r : 0<a := prod_pos (fun z v=>positiva (q.trans_le (f _ v).1))
  apply Nat.le_of_mul_le_mul_right _ r
  calc
    _ = base m*((2^j*iterar j x)^6*a) := by ring
    _ ≤ base m*((3^peso j x*x)^6*b) := Nat.mul_le_mul_left _ (conserva p d)
    _ = (3^peso j x*x)^6*(base m*b) := by ring
    _ ≤ (3^peso j x*x)^6*((base m+12*peso j x)*a) := Nat.mul_le_mul_left _ e
    _ = _ := by ring

theorem universal (p : 0<x) (d : Distintos x j) :
    (2^j*iterar j x)^6 ≤ (1+12*peso j x)*(3^peso j x*x)^6 := by
  have u := sexta p d (by decide : 0<1) (fun i _ _=>BasesPadres.positivo i x p)
  rwa [show base 1=1 by decide,one_mul] at u

theorem bajo (p : 0<x) (d : Distintos x j) (h : 3^peso j x≤2^j*C) :
    (iterar j x)^6≤(1+12*peso j x)*(C*x)^6 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2^j)^6)
  calc
    _ = (2^j*iterar j x)^6 := by rw [mul_pow]
    _ ≤ _ := universal p d
    _ ≤ (1+12*peso j x)*(2^j*C*x)^6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _)
    _ = _ := by ring

end CodexBPrecioSexto

#print axioms CodexBPrecioSexto.sexta
#print axioms CodexBPrecioSexto.universal
#print axioms CodexBPrecioSexto.bajo
