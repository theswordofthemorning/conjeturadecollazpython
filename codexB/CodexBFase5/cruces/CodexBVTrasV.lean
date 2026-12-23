import CodexBNudoDeV

/- Codex B · Si el recorrido visita la V de y, puede sustituir
   a y desde esa V. La cota de la cima anterior impide que la
   siguiente V haya aparecido ya en el primer tramo. -/
namespace CodexBVTrasV
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBNudoDeV
open CodexBUltimoBrazo CodexBEnlaceDeV CodexBRachaDeEnlace CodexBTramosAltos
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {x y z u m n i l r s : ℕ}

def Fuerte (d x y : ℕ) :=
  Cierre d x y ∧ 262144*x<V y ∧ Tope x (d+1) (65536*V y)

theorem pico (p : Alto x u m) (q : Tope x m (131072*x)) (c : 2*x<u)
    (a : 0<x) (b : y%2=1) (v : V y%9≠7) (h : 0<l) (g : l≤15)
    (e : Racha 64 u (2^l*V y)) : Fuerte (m+128+l-1) x y := by
  have t : 2^l*V y≤32768*V y :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) g)
  have f := escala (A:=3^64) (B:=2^64) (z:=u) (by decide +kernel) t e
  refine ⟨arma p q c a b v h g e,by omega,?_⟩
  obtain ⟨w,z,_⟩ := CodexBRachaDeEnlace.avanza e
  rw [Nat.sub_add_cancel (by omega)]
  exact junta_tope (une p w).1
    (junta_tope p.1 (aumenta q (by omega)) (aumenta z (by omega)))
    (aumenta (divisiones _ _).2.1 (by omega))

theorem fuerte (g : Nudo r s x y) : Fuerte (bitsV s+tritosV r) x y := by
  obtain ⟨p,q,e⟩ := g
  have a := principio p.1 (x/589824)
  have b := positivo p.1 (x/589824)
  have d := rasgos q.1 (y/589824)
  rw [←origen p] at a b
  rw [←origen q] at d
  obtain ⟨i,l,_⟩ := giro q.1
  rw [show bitsV s+tritosV r=16+peso 16 r+128+baja s-1 by rw [bitsV,tritosV];omega]
  exact pico a.1 a.2.1 a.2.2 b d.1 d.2 i l e

theorem relevo (p : Cierre m x y) (h : 0 < i) :
    camino (m+i) x=camino i y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
  rw [←add_assoc,camino_suma,p.2.2.2.1.1,camino_suma,(da p).2.2.1]

theorem dos (p : Fuerte m x y) (q : Fuerte n y z) : Fuerte (m+n) x z := by
  have a := p.1.1
  have b := q.1.1
  have xy := (da p.1).2.1.2.1
  have l : 65536*V y<V z := by
    have k := q.2.1
    rw [V] at k
    rw [V,V]
    omega
  have yz := q.2.1
  have e : 0<n := by
    by_contra! t
    have f := q.1.2.2.2.2.1
    rw [Nat.eq_zero_of_le_zero t,camino] at f
    omega
  have r : ∀ i, m < i → camino i x=camino (i-m) y := by
    intro i hi
    have t := relevo p.1 (show 0 < i-m by omega)
    rwa [Nat.add_sub_of_le hi.le] at t
  refine ⟨⟨a,by omega,q.1.2.2.1,⟨?_,?_⟩,⟨?_,q.1.2.2.2.2.2.1,?_⟩⟩,by omega,?_⟩
  · rw [add_assoc,relevo p.1 (by omega),q.1.2.2.2.1.1]
  · intro i hi t
    by_cases u : i≤m
    · exact p.1.2.2.2.1.2 _ hi (by omega)
    rw [r _ (by omega)]
    exact xy.trans (q.1.2.2.2.1.2 _ (by omega) (by omega))
  · rw [relevo p.1 e,q.1.2.2.2.2.1]
  · intro i hi
    by_cases u : i≤m
    · exact ((p.2.2 _ (by omega : i≤m+1)).trans_lt l).ne
    rw [r _ (by omega)]
    exact q.1.2.2.2.2.2.2 _ (by omega)
  intro i hi
  by_cases u : i≤m
  · exact (p.2.2 _ (by omega : i≤m+1)).trans (by omega)
  rw [r _ (by omega)]
  exact q.2.2 _ (by omega)

end CodexBVTrasV
#print axioms CodexBVTrasV.fuerte
#print axioms CodexBVTrasV.relevo
#print axioms CodexBVTrasV.dos
