/- Si la congruencia empieza después de t entradas, se cobra el peso de ese prefijo. -/
import TransporteRacional
namespace Camaleonas
open Salidas TresUnos

theorem techo_doble {t f x y : Nat} (hx : peso t x≤f) (hy : peso t y≤f) :
    2^t*max (iterar t x) (iterar t y) ≤ 2^(2*f)*max x y+3^t := by
  have he (z : Nat) (hp : peso t z≤f) (hz : z≤max x y) :
      2^t*iterar t z≤2^(2*f)*max x y+3^t := by
    apply Nat.le_trans (Dirigir.producto t z).2
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul _ hz
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hp)
      (Nat.pow_le_pow_left (by decide) _)
  rcases Nat.le_total (iterar t y) (iterar t x) with h|h
  · rw [Nat.max_eq_left h]; exact he _ hx (Nat.le_max_left _ _)
  rw [Nat.max_eq_right h]; exact he _ hy (Nat.le_max_right _ _)

theorem retroceder_fraccion {t f x y l r : Nat} (hx : 0<x)
    (hp : peso t x≤f) (hq : peso t y≤f)
    (hc : Separador l r (iterar t x) (iterar t y)) (hl : 5*(r+2)+3*t<5*l) :
    2^(t+l) ≤ 2^(r+1+2*f+1)*max x y := by
  have ha := separar_fraccion (CambiosFantasma.positivo hx t) hc
  have he := Nat.mul_le_mul_left (2^t) ha
  rw [←Nat.pow_add,Nat.mul_left_comm] at he
  have hu := Nat.le_trans he (Nat.mul_le_mul_left _ (techo_doble hp hq))
  rcases Nat.le_total (2^(2*f)*max x y) (3^t) with h|h
  · have hb := Nat.le_trans hu (Nat.mul_le_mul_left _
      (show 2^(2*f)*max x y+3^t≤2*3^t by omega))
    rw [←Nat.mul_assoc,←Nat.pow_succ] at hb
    have hw := Nat.pow_le_pow_left hb 5
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm t 5,Nat.pow_mul 3 5] at hw
    have h₁ : (3^5)^t≤2^(8*t) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have := Nat.le_trans hw (Nat.mul_le_mul_left _ h₁)
    rw [←Nat.pow_add] at this
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp this
    omega
  · apply Nat.le_trans hu
    rw [Nat.pow_succ 2 (r+1+2*f),Nat.pow_add 2 (r+1),Nat.mul_right_comm _ (2^(2*f)) 2,
        Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

def Interior (j x : Nat) :=
  ∃ t l r d f, t+l≤j/2 ∧ 2*peso (j/2) x≤peso j x+d ∧
    peso t x≤f ∧ peso t (iterar (j/2) x)≤f ∧ 5*(r+2)+3*t<5*l ∧
    5*(j/2-(t+l)+(r+1+2*f)+d)≤2*(j/2) ∧
    Separador l r (iterar t x) (iterar t (iterar (j/2) x))

theorem tamano_interior {j x : Nat} (hx : 0<x) (hn : NivelDePeso j (peso j x))
    (hs : Interior j x) : 2^(5*(j/2))≤x^12 := by
  obtain ⟨t,l,r,d,f,ht,hm,hp,hq,hl,hd,hc⟩ := hs
  have hb := retroceder_fraccion hx hp hq hc hl
  have hh : 224≤j/2 := by obtain ⟨k,hk,hr⟩ := hn; omega
  apply margen_fraccion hh ht hd (maximo_peso hn hm)
  rw [Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hb)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (comparar_maximo _ _)

theorem interior_desde_uno {u q k x : Nat} (hf : FilaDePeso u q) (hk : 0<k)
    (hx : 0<x) (hp : peso (u*k) x=q*k) (hs : Interior (u*k) x) :
    (2^u*q^q*(u-q)^(u-q))^k ≤ x*(u^u)^k := by
  have hn : NivelDePeso (u*k) (peso (u*k) x) := by
    refine ⟨k,hk,?_⟩
    rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
  exact entropia_tamano hf hk (tamano_interior hx hn hs)

#print axioms retroceder_fraccion
#print axioms interior_desde_uno
end Camaleonas
