import CodexBSexta

/- Codex B · Producto de los impares vistos antes de la fecha n.
   Basta que no se repitan esos impares. -/
namespace CodexBImparesDistintos
open Finset Salidas Reinicios CodexBSexta
variable {n i x y m : ℕ}

def sitios (x : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 =>
    if iterar n x%2=1 then insert (iterar n x) (sitios x n) else sitios x n

def Distintos (x n : ℕ) :=
  ∀ i<n, ∀ j< i, iterar i x%2=1 → iterar j x≠iterar i x

theorem mem : y∈sitios x n ↔ ∃ i<n, iterar i x=y ∧ y%2=1 := by
  induction n with
  | zero => simp [sitios]
  | succ n ih =>
    rw [sitios]
    split
    · rename_i g
      rw [mem_insert,ih]
      constructor
      · rintro (rfl|⟨k,p,e,t⟩)
        · exact ⟨n,by omega,rfl,g⟩
        exact ⟨k,by omega,e,t⟩
      rintro ⟨j,p,e,u⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with rfl|v
      · exact .inl e.symm
      exact .inr ⟨j,v,e,u⟩
    rename_i g
    rw [ih]
    constructor
    · rintro ⟨k,p,e,t⟩
      exact ⟨k,by omega,e,t⟩
    rintro ⟨j,p,e,u⟩
    exact ⟨j,by by_contra! k;rw [show j=n by omega] at e;omega,e,u⟩

theorem anterior (d : Distintos x (n+1)) : Distintos x n :=
  fun i h=>d i (by omega)

theorem nuevo (d : Distintos x (n+1)) (g : iterar n x%2=1) :
    iterar n x∉sitios x n := by
  intro q
  obtain ⟨i,u,e,_⟩ := mem.mp q
  exact d n (by omega) i u g e

theorem peso_uno (n x : ℕ) :
    peso (n+1) x=peso n x+iterar n x%2 := by rw [Cota.sumaPeso];simp [peso]

theorem tamanio (d : Distintos x n) : (sitios x n).card=peso n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [peso_uno,sitios]
    split
    · rename_i g
      rw [card_insert_of_notMem (nuevo d g),g,ih (anterior d)]
    rw [show iterar n x%2=0 by omega,ih (anterior d),add_zero]

theorem conserva (p : 0<x) (d : Distintos x n) :
    (2^n*iterar n x)^6*(∏ z∈sitios x n,base z) ≤
      (3^peso n x*x)^6*(∏ z∈sitios x n,(base z+12)) := by
  induction n with
  | zero => simp [iterar,peso,sitios]
  | succ n ih =>
    have g := ih (anterior d)
    rw [CodexBVisita.paso,peso_uno,sitios,pow_succ 2 n,mul_assoc]
    split
    · rename_i o
      have e : 2*T (iterar n x)=3*iterar n x+1 := by unfold T;split <;> omega
      rw [prod_insert (nuevo d o),prod_insert (nuevo d o),o,e,pow_succ]
      let y := iterar n x
      let a := ∏ z∈sitios x n,base z
      let b := ∏ z∈sitios x n,(base z+12)
      have l := sexto (BasesPadres.positivo n x p)
      calc
        _ = (2^n)^6*a*(base y*(3*y+1)^6) := by unfold a y;ring
        _ ≤ (2^n)^6*a*((base y+12)*(3*y)^6) := Nat.mul_le_mul_left _ l
        _ = 3^6*(base y+12)*((2^n*iterar n x)^6*a) := by unfold y;ring
        _ ≤ 3^6*(base y+12)*((3^peso n x*x)^6*b) := Nat.mul_le_mul_left _ g
        _ = _ := by unfold b y;ring
    have e : 2*T (iterar n x)=iterar n x := by unfold T;split <;> omega
    rw [e,show iterar n x%2=0 by omega,add_zero]
    exact g

end CodexBImparesDistintos

#print axioms CodexBImparesDistintos.tamanio
#print axioms CodexBImparesDistintos.conserva
