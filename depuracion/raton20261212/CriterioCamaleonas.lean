/- Cota de tamaño con coste creciente y criterio universal de llegada. -/
import EspectroCamaleonas
import FrecuenciaSesentaTres
namespace Camaleonas
open Salidas TresUnos Copa FrecuenciaSesentaTres

def tramos (j x : Nat) := R (bits j x)

theorem pendiente (j x : Nat) : 8*tramos j x+6*peso j x≤7*j+7 := by
  have h := (cotas (bits j x)).2.1
  have ht := contar j x
  unfold tramos
  omega

theorem precio_variable {x j : Nat} (hx : 0<x) (hn : ¬ Antes x (j+80)) :
    400*tramos j x < 161*j+350+189*(x.log2+1) := by
  have h := FrecuenciaSesentaTres.alto hx hn
  have ht := pendiente j x
  omega

theorem certificado {x j : Nat} (hx : 0<x)
    (h : 161*j+350+189*(x.log2+1) ≤ 400*tramos j x) :
    Antes x (j+80) := by
  apply Classical.byContradiction
  intro hn
  exact (Nat.not_lt_of_ge h) (precio_variable hx hn)

theorem alternante (k : Nat) : coste 1 (bits (2*k) 1)=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,bits,bits,coste,coste]
    change 0+(1+coste 1 (bits (2*k) 1))=k+1
    omega

theorem despues_del_uno {x t : Nat} (ht : iterar t x=1) (k : Nat) :
    k≤tramos (t+2*k) x := by
  unfold tramos
  rw [separar,ht]
  have hh := acotar (bits (2*k) 1) 1
  rw [alternante] at hh
  exact Nat.le_trans hh (juntar_palabras _ _).1

theorem reconoce {x : Nat} (hx : 0<x) : Llega x ↔
    ∃ j, 161*j+350+189*(x.log2+1) ≤ 400*tramos j x := by
  constructor
  · rintro ⟨t,ht⟩
    let k := 3*(t+x.log2+4)
    refine ⟨t+2*k,?_⟩
    have := despues_del_uno ht k
    unfold k at *
    omega
  · rintro ⟨j,h⟩
    obtain ⟨i,_,hi⟩ := certificado hx h
    exact ⟨i,hi⟩

theorem bajar {x j : Nat} (hx : 0<x) (hn : ¬ Antes x (j+80))
    (h : 161*j+350 < 400*tramos j x) : iterar j x<x := by
  obtain ⟨_,hp⟩ := FrecuenciaSesentaTres.producto hx hn
  apply Nat.lt_of_not_ge
  intro he
  have hc := Nat.mul_le_mul_left (2^(63*j)) (Nat.pow_le_pow_left he 63)
  have hd := Nat.le_of_mul_le_mul_right (Nat.le_trans hc hp)
    (Nat.pow_pos (n:=63) hx)
  have hu := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hd
  have := pendiente j x
  omega

theorem criterio :
    (∀ x, 0<x → Llega x) ↔ ∀ x, 0<x → ∃ j, 161*j+350 < 400*tramos j x := by
  constructor
  · intro h x hx
    obtain ⟨j,hj⟩ := (reconoce hx).mp (h x hx)
    exact ⟨j,by omega⟩
  intro h x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    obtain ⟨j,hj⟩ := h x hx
    by_cases ht : Antes x (j+80)
    · obtain ⟨i,_,hi⟩ := ht
      exact ⟨i,hi⟩
    have hb := bajar hx ht hj
    exact (Copa.avanza x j).mp (ih _ hb (FrecuenciaSesentaTres.producto hx ht).1)

#print axioms pendiente
#print axioms precio_variable
#print axioms certificado
#print axioms reconoce
#print axioms bajar
#print axioms criterio
end Camaleonas
