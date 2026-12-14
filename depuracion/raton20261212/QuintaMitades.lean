/- La cobertura por los dos extremos admite un umbral efectivo desde k=1. -/
import TramoComun
import ReduccionMitades
namespace Camaleonas
open Salidas TresUnos

def Centro (j x : Nat) :=
  ∃ t l, t+l≤j/2 ∧ 4*(j/2)≤5*l ∧ Comun t l x (iterar (j/2) x)

theorem margen_centro {h t l M x : Nat} (hh : 100≤h) (ht : t+l≤h) (hl : 4*h≤5*l)
    (hm : M^6≤2^(7*h+6*(h-(t+l))+4)) (he : 2^(h+l)≤2^t*(M*x+3^h)) :
    2^(5*h)≤x^12 := by
  rcases Nat.le_total (M*x) (3^h) with ha|ha
  · have hb := Nat.le_trans he (Nat.mul_le_mul_left _ (show M*x+3^h≤2*3^h by omega))
    have hw := Nat.pow_le_pow_left hb 17
    rw [←Nat.mul_assoc,←Nat.pow_succ,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,
      ←Nat.pow_mul,Nat.mul_comm h 17,Nat.pow_mul 3 17] at hw
    have ha : (3^17)^h≤2^(27*h) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have := Nat.le_trans hw (Nat.mul_le_mul_left _ ha)
    rw [←Nat.pow_add] at this
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp this
    omega
  · have hb := Nat.le_trans he (Nat.mul_le_mul_left _ (show M*x+3^h≤2*(M*x) by omega))
    rw [←Nat.mul_assoc,←Nat.pow_succ] at hb
    have hw := Nat.pow_le_pow_left hb 12
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hw
    have hc := Nat.pow_le_pow_left hm 2
    rw [←Nat.pow_mul,←Nat.pow_mul] at hc
    have ha := Nat.le_trans hw (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc))
    rw [←Nat.mul_assoc,←Nat.pow_add] at ha
    apply Nat.le_of_mul_le_mul_left (c:=2^((t+1)*12+(7*h+6*(h-(t+l))+4)*2)) _ (Nat.pow_pos (by decide : 0<2))
    apply Nat.le_trans _ ha
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tamano_centro {j x : Nat} (hx : 0<x) (hn : NivelDePeso j (peso j x))
    (hc : Centro j x) : 2^(5*(j/2))≤x^12 := by
  obtain ⟨t,l,ht,hl,hc⟩ := hc
  obtain ⟨hp,hm⟩ := extremos_comunes hn hc ht hl
  have hb := separar_comun hc ht (mitades_distintas hx hn) hp
  have hh : 100≤j/2 := by obtain ⟨k,hk,hr⟩ := hn; omega
  apply margen_centro hh ht hl (maximo_peso hn hm)
  have ha : 2^l ≤ 2^t*max x (iterar (j/2) x) := Nat.le_trans hb
    (Nat.max_le.mpr ⟨Nat.le_trans (techo_iterar t x) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)),
      Nat.le_trans (techo_iterar t _) (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))⟩)
  rw [Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (comparar_maximo _ _)

theorem centro_desde_uno {u q k x : Nat} (hf : FilaDePeso u q) (hk : 0<k)
    (hx : 0<x) (hp : peso (u*k) x=q*k) (hc : Centro (u*k) x) :
    (2^u*q^q*(u-q)^(u-q))^k ≤ x*(u^u)^k := by
  have hn : NivelDePeso (u*k) (peso (u*k) x) := by
    refine ⟨k,hk,?_⟩
    rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
  have ht := tamano_centro hx hn hc
  have ha : 2^(9*u/50*k)≤x := by
    apply (Nat.pow_le_pow_iff_left (n:=12) (by decide)).mp
    rw [←Nat.pow_mul]
    apply Nat.le_trans _ ht
    apply Nat.pow_le_pow_right (by decide)
    rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
  apply Nat.le_trans (Nat.pow_le_pow_left (entropia_fila hf) k)
  rw [Nat.mul_pow,←Nat.pow_mul]
  exact Nat.mul_le_mul_right _ ha

#print axioms margen_centro
#print axioms tamano_centro
#print axioms centro_desde_uno
end Camaleonas
