/- Basta LBH con una pérdida exponencial pequeña en los perfiles de máximos. -/
import EquivalenciaCortes
import PlazoTresNiveles

namespace Camaleonas
open Salidas TresUnos TresNiveles

def Debil (u q k y : Nat) :=
  (2^u*q^q*(u-q)^(u-q))^k ≤ y*2^(k/6)*(u^u)^k

theorem incompatible {u q d w c b e f k y : Nat} (he : Escalon u q d w c b e f)
    (hk : 0<k) (hc : 3^(w*k)*y ≤ 2^(d*k+4*k/5)) : ¬ Debil u q k y := by
  intro h
  obtain ⟨hf,hm,_⟩ := datos_escalon he
  have ht := Nat.pow_le_pow_left hm k
  rw [Nat.mul_pow (2^(d+1)),←Nat.pow_mul,Nat.add_mul,Nat.one_mul,
    Nat.mul_pow (3^w),←Nat.pow_mul 3] at ht
  have hb := Nat.le_trans ht (Nat.mul_le_mul_left _ h)
  rw [←Nat.mul_assoc (3^(w*k)),←Nat.mul_assoc (3^(w*k))] at hb
  have hu : 0<u := by cases he <;> decide
  have ha := Nat.le_of_mul_le_mul_right hb (Nat.pow_pos (Nat.pow_pos hu))
  have hl := Nat.le_trans ha (Nat.mul_le_mul_right (2^(k/6)) hc)
  rw [←Nat.pow_add] at hl
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hl
  omega

theorem debil_sin_perdida {u q k y : Nat}
    (h : (2^u*q^q*(u-q)^(u-q))^k ≤ y*(u^u)^k) : Debil u q k y := by
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))

theorem cabe_polinomio {u k C : Nat} (hu : u≤654) (hk : 2048≤k)
    (hc : 16*(3*C*(3*C))≤k) : (u*k)^C ≤ 2^(k/6) := by
  have hl := TresNiveles.logaritmo (C:=3*C) hk hc
  have he := Nat.mul_le_mul (Nat.le_trans hu (by decide : 654≤2^10))
    (Nat.le_of_lt (Nat.lt_log2_self (n:=k)))
  have ht := Nat.pow_le_pow_left he C
  rw [←Nat.pow_add,←Nat.pow_mul,show 10+(k.log2+1)=11+k.log2 by omega] at ht
  apply Nat.le_trans ht
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_left_comm (11+_) 3] at hl
  omega

def ParaPerfiles (P : Nat → Nat → Nat → Prop) :=
  ∃ K : Nat, ∀ u q d w c b e f k a y : Nat, Escalon u q d w c b e f → K≤k →
    Perfil u q d c b k a y → ¬ Resuelta (u*k) y → ¬ P (u*k) a y → Debil u q k y

theorem basta_perfil (h : ParaPerfiles (fun _ _ _ => False)) : Universal := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,u,q,d,w,c,b,e,f,_,_,he,hs⟩ := testigos_fijos hn
  obtain ⟨K,hk⟩ := h
  obtain ⟨k,a,y,ht,hp,_,hc⟩ := hs K
  have hh := incompatible he hp.escala hc
  have hy : 0<y := by have := hp.unidad; omega
  have hr : ¬ Resuelta (u*k) y := fun h => hh (debil_sin_perdida
    (resuelta_desde_uno (datos_escalon he).1 hp.escala hy hp.objetivo h))
  exact hh (hk _ _ _ _ _ _ _ _ k a y he ht hp hr id)

theorem basta_polinomio {C K : Nat}
    (h : ∀ u q d w c b e f k a y : Nat, Escalon u q d w c b e f → K≤k →
      Perfil u q d c b k a y → (2^u*q^q*(u-q)^(u-q))^k ≤ y*(u*k)^C*(u^u)^k) :
    Universal := by
  apply basta_perfil
  refine ⟨K+2048+16*(3*C*(3*C)),?_⟩
  intro u q d w c b e f k a y he hk hp _ _
  have hu : u≤654 := by cases he <;> decide
  exact Nat.le_trans (h _ _ _ _ _ _ _ _ k a y he (by omega) hp)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cabe_polinomio hu (by omega) (by omega))))

#print axioms incompatible
#print axioms basta_perfil
#print axioms basta_polinomio
end Camaleonas
