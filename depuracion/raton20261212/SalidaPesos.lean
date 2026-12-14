/- Separación de los relojes en la salida de la imitación. -/
import SalidaIndice
namespace SalidaIndice
open Salidas TresUnos SeparacionP SieteRelojes FijoP

def Reune (r t d H : Nat) :=
  ∃ i j, i≤tiempo r+H ∧ j≤tiempo r+H ∧ iterar i (punto r t)=iterar j (destino (punto r t) d)

theorem ajustar {r t d H : Nat} (ht : t%2=1) (hd : 1≤d) (hu : d≤7) (hr : H≤815+2*r+2)
    (hc : Reune r t d H) : Alineado H 2 1 0 (grupo d) (z r t) := by
  obtain ⟨i,j,hi,hj,he⟩ := hc
  have hl := FijoP.grande (t:=t) (by omega : 815≤815+2*r) hr (by omega)
  rw [show 815+2*r+57=tiempo r by unfold tiempo; omega] at hl
  have hy := he
  rw [punto_y] at hy
  obtain ⟨hij,hp⟩ := separar (by decide) hu hi hj (enteros _) hl hy
  subst j
  rw [←punto_y] at hp
  exact (FijoP.traducir hd hu r t H).mp (prolongar hi he hp)

theorem exigir {r t c d k l n : Nat} (ht : t%2=1) (hc : c=3 ∨ c=5)
    (hd : 1≤d) (hu : d≤7) (hk : 460≤k) (hr : k+l≤815+2*r+2)
    (hz : z r t+c=2^k*n) (hh : Reune r t d (k+l)) :
    if Elegido c d then distancia c≤l
    else k+8≤3*l ∧ (c=3 → d=1 → 4*k≤11*l+31) := by
  obtain ⟨_,hp,hq⟩ := estado hc hd hu hk hz
  have he := (ajustar ht hd hu hr hh).2
  rw [Nat.pow_zero,Nat.one_mul,Nat.add_zero,InicioTernario.peso_suma,
    InicioTernario.peso_suma k l (1+_),hp] at he
  have := Dirigir.peso_le l (iterar k (1+3^(grupo d)*z r t))
  split
  next hv =>
    rw [if_pos hv] at hq
    omega
  next hv =>
    rw [if_neg hv] at hq
    refine ⟨by omega,fun h3 h1 => ?_⟩
    have := hq.2 h3 h1
    omega

theorem solos {r t c d k n : Nat} (ht : t%2=1) (hc : c=3 ∨ c=5)
    (hd : 1≤d) (hu : d≤7) (hk : 768≤k) (hr : k≤r)
    (hz : z r t+c=2^k*n) (hn : ¬Elegido c d) : ¬ Reune r t d (k+k/3) := by
  intro hh
  have h := exigir ht hc hd hu (by omega) (by omega : k+k/3≤815+2*r+2) hz hh
  rw [if_neg hn] at h
  omega

theorem primero {r t k n : Nat} (ht : t%2=1) (hk : 768≤k) (hr : k≤r)
    (hz : z r t+3=2^k*n) : ¬ Reune r t 1 (k+(4*k-32)/11) := by
  intro hh
  have h := exigir ht (Or.inl rfl) (by decide : 1≤1) (by decide) (by omega)
    (by omega : k+(4*k-32)/11≤815+2*r+2) hz hh
  rw [if_neg (by decide : ¬Elegido 3 1)] at h
  have := h.2 rfl rfl
  omega

#print axioms exigir
#print axioms solos
#print axioms primero
end SalidaIndice
