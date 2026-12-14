/- Separación efectiva por una congruencia de la diferencia de las dos entradas. -/
import QuintaMitades
namespace Camaleonas
open Salidas TresUnos

def Separador (l r x y : Nat) :=
  ∃ (a : Int) (b : Nat), 0<b ∧ b≤2^r ∧ a.natAbs≤2^r ∧
    (b:Int)*((x:Int)-y)≠a ∧ (2:Int)^l ∣ (b:Int)*((x:Int)-y)-a

theorem separar_fraccion {l r x y : Nat} (hx : 0<x) (hs : Separador l r x y) :
    2^l ≤ 2^(r+1)*max x y := by
  obtain ⟨a,b,_,hb,ha,hne,hd⟩ := hs
  have hm : 0<max x y := by omega
  have h₀ : (b:Int)*((x:Int)-y)-a≠0 := by omega
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr h₀)
    (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_pow] at hl
  have hu := Nat.le_trans hl (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hu
  apply Nat.le_trans hu
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hb (by omega)) (Nat.le_trans ha (Nat.le_mul_of_pos_right _ hm))

def Racional (j x : Nat) :=
  ∃ l r d, l≤j/2 ∧ 2*peso (j/2) x≤peso j x+d ∧
    5*(j/2-l+r+d)≤2*(j/2) ∧ Separador l r x (iterar (j/2) x)

theorem margen_fraccion {h M x r l d : Nat} (hh : 224≤h) (ht : l≤h)
    (hd : 5*(h-l+r+d)≤2*h) (hm : M^6≤2^(7*h+6*d+4))
    (he : 2^(h+l)≤2^(r+1)*(M*x+3^h)) : 2^(5*h)≤x^12 := by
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
    apply Nat.le_of_mul_le_mul_left (c:=2^((r+2)*12+(7*h+6*d+4)*2)) _
      (Nat.pow_pos (by decide : 0<2))
    apply Nat.le_trans _ ha
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tamano_fraccion {j x : Nat} (hx : 0<x) (hn : NivelDePeso j (peso j x))
    (hs : Racional j x) : 2^(5*(j/2))≤x^12 := by
  obtain ⟨l,r,d,ht,hm,hd,hc⟩ := hs
  have hb := separar_fraccion hx hc
  have hh : 224≤j/2 := by obtain ⟨k,hk,hr⟩ := hn; omega
  apply margen_fraccion hh ht hd (maximo_peso hn hm)
  rw [Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hb)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (comparar_maximo _ _)

theorem entropia_tamano {u q k x : Nat} (hf : FilaDePeso u q)
    (hk : 0<k) (ht : 2^(5*(u*k/2))≤x^12) :
    (2^u*q^q*(u-q)^(u-q))^k ≤ x*(u^u)^k := by
  have ha : 2^(9*u/50*k)≤x := by
    apply (Nat.pow_le_pow_iff_left (n:=12) (by decide)).mp
    rw [←Nat.pow_mul]
    apply Nat.le_trans _ ht
    apply Nat.pow_le_pow_right (by decide)
    rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
  apply Nat.le_trans (Nat.pow_le_pow_left (entropia_fila hf) k)
  rw [Nat.mul_pow,←Nat.pow_mul]
  exact Nat.mul_le_mul_right _ ha

theorem fraccion_desde_uno {u q k x : Nat} (hf : FilaDePeso u q) (hk : 0<k)
    (hx : 0<x) (hp : peso (u*k) x=q*k) (hs : Racional (u*k) x) :
    (2^u*q^q*(u-q)^(u-q))^k ≤ x*(u^u)^k := by
  have hn : NivelDePeso (u*k) (peso (u*k) x) := by
    refine ⟨k,hk,?_⟩
    rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
  exact entropia_tamano hf hk (tamano_fraccion hx hn hs)

#print axioms separar_fraccion
#print axioms tamano_fraccion
#print axioms fraccion_desde_uno
end Camaleonas
