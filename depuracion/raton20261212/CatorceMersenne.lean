import RelojesMersenne
import OptimoMersenne
namespace PruebaM
open Salidas TresUnos

theorem iguales {a b u v t : Nat} (ha : a<t) (hb : b<t) :
    a+3^u*t=b+3^v*t ↔ a=b ∧ u=v := by
  refine ⟨?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  intro he
  have hc := congrArg (· % t) he
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hc
  rw [hc] at he
  have hz := Nat.eq_of_mul_eq_mul_right (by omega : 0<t) (Nat.add_left_cancel he)
  refine ⟨hc,Nat.le_antisymm ?_ ?_⟩
  · exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq hz)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq hz.symm)

theorem clase {a t : Nat} (hp : prueba a) (ht : 3^19≤t) :
    iterar 14 (a+2^14*t)=iterar 14 (tramo a+2^14*(81*t)) ↔ a=9944 ∨ a=10416 := by
  obtain ⟨ha,hb,he⟩ := hp
  rw [trasladar,trasladar,←Nat.mul_assoc (3^_) 81,show 81=3^4 by decide,←Nat.pow_add,
      iguales (Nat.lt_of_lt_of_le ha ht) (Nat.lt_of_lt_of_le hb ht),and_comm]
  exact he

theorem modulo (n : Nat) :
    Corto (32+2*n) (36+2*n) 14 ↔ Z (32+2*n)%16384=9944 ∨ Z (32+2*n)%16384=10416 := by
  let x := Z (32+2*n)
  let a := x%16384
  let t := x/16384
  have he : Z (32+2*n)=a+2^14*t := (Nat.mod_add_div x 16384).symm
  have hp : 3^(32+2*n)%8=1 := by
    rw [show 32+2*n=2*(16+n) by omega,Nat.pow_mul,Nat.pow_mod]; simp
  have hx := suma_uno (32+2*n)
  have ha : prueba a := by
    have hh : a<16384 := Nat.mod_lt _ (by decide)
    have hm : a=8*(a/8) := by omega
    rw [hm]
    exact tabla ⟨a/8, by omega⟩
  have ht : 3^19≤t := by
    have hh : a<16384 := Nat.mod_lt _ (by decide)
    have hl := Nat.pow_le_pow_right (by decide : 0<3) (show 32≤32+2*n by omega)
    omega
  have h2 := suma_uno (36+2*n)
  have h3 : 3^(36+2*n)=3^(32+2*n)*3^4 := by rw [←Nat.pow_add,show 32+2*n+4=36+2*n by omega]
  rw [h3,←hx] at h2
  have hd : Z (36+2*n)=tramo a+2^14*(81*t) := by unfold tramo; omega
  rw [reloj (by omega) (by omega)]
  change _ ↔ a=9944 ∨ a=10416
  rw [he,hd]
  exact clase ha ht

#print axioms modulo

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

theorem exponente (n : Nat) : 3^(32+2*n)%16384=9^(n%2048)*3^32%16384 := by
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm]
  have he : 9^n%16384=9^(n%2048)%16384 := by
    calc
      _ = 9^(n%2048+2048*(n/2048))%16384 := by rw [Nat.mod_add_div]
      _ = _ := by
        rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (9^2048),
          show 9^2048%16384=1 by decide +kernel,Nat.one_pow,Nat.mul_one,Nat.mod_mod]
  change 9^n*3^32%16384=_
  rw [Nat.mul_mod,he,←Nat.mul_mod]

theorem catorce (n : Nat) :
    Corto (32+2*n) (36+2*n) 14 ↔ n%2048=627 ∨ n%2048=1006 := by
  rw [modulo]
  have hv := exponente n
  have ha : 9^627*3^32%16384=9945 := by decide +kernel
  have hb : 9^1006*3^32%16384=10417 := by decide +kernel
  have hs := suma_uno (32+2*n)
  have hi : n%2048<2^11 := Nat.mod_lt _ (by decide)
  have ho : 3^32%2=1 := by decide
  constructor
  · rintro (h|h)
    · exact Or.inl (Retiro.unicos ho hi (by decide) (by
        change 9^(n%2048)*3^32%16384=9^627*3^32%16384
        rw [←hv,ha]
        clear ha hb hv
        omega))
    exact Or.inr (Retiro.unicos ho hi (by decide) (by
      change 9^(n%2048)*3^32%16384=9^1006*3^32%16384
      rw [←hv,hb]
      clear ha hb hv
      omega))
  rintro (h|h)
  · rw [h,ha] at hv
    omega
  rw [h,hb] at hv
  omega

#print axioms exponente
#print axioms catorce

theorem reduces : Mersenne ↔ ∀ n, ¬Cubierto (36+2*n) → n%2048≠627 →
    Alturas.Primero (PuentesP.Nucleo 16180 (9^n)) := by
  rw [reduccion]
  constructor
  · exact fun h n hc _ => h n hc
  intro h n hc
  by_cases he : n%2048=627
  · obtain ⟨i,j,_,_,hh⟩ := (catorce n).mpr (Or.inl he)
    exact (par_nueve n).mpr ⟨i,j,hh⟩
  exact h n hc he

#print axioms reduces

theorem penultimo {a : Nat} (h : a=9944 ∨ a=10416) (t : Nat) :
    iterar 13 (a+2^14*t) ≠ iterar 13 (tramo a+2^14*(81*t)) := by
  have hp : iterar 13 a%2=0 ∧ iterar 13 (tramo a)%2=1 := by
    rcases h with rfl|rfl <;> decide +kernel
  rw [show 2^14=2^13*2 by decide,Nat.mul_assoc,Nat.mul_assoc (2^13) 2,
    trasladar,trasladar,Nat.mul_left_comm _ 2,Nat.mul_left_comm (3^_) 2]
  omega

theorem trece (n : Nat) : ¬Corto (32+2*n) (36+2*n) 13 := by
  intro h
  have h14 : Corto (32+2*n) (36+2*n) 14 := by
    obtain ⟨i,j,hi,hj,hh⟩ := h
    exact ⟨i,j,by omega,by omega,hh⟩
  let x := Z (32+2*n)
  let a := x%16384
  let t := x/16384
  have he : Z (32+2*n)=a+2^14*t := (Nat.mod_add_div x 16384).symm
  have hx := suma_uno (32+2*n)
  have h2 := suma_uno (36+2*n)
  have h3 : 3^(36+2*n)=3^(32+2*n)*3^4 := by rw [←Nat.pow_add,show 32+2*n+4=36+2*n by omega]
  rw [h3,←hx] at h2
  have hd : Z (36+2*n)=tramo a+2^14*(81*t) := by unfold tramo; omega
  rw [reloj (by omega) (by omega),he,hd] at h
  exact penultimo (a:=a) ((modulo n).mp h14) t h

#print axioms trece
end PruebaM
