import CuatroEsperas
import Demora

/-!
  Lectura de la tabla a cualquier escala. Se utilizan los residuos de
  la pendiente y de la diferencia aditiva, incluida la diferencia negativa.
-/
namespace TresPistas
open Fuse Fuse.Linear

theorem lee_fila {n x : ℕ} (h : filas n=true) (hx : x<n) :
    casillas x 512=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [filas,Bool.and_eq_true] at h
    by_cases e : x=n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

theorem lee_casilla {x y n : ℕ} (h : casillas x n=true) (hy : y<n) :
    paso (8*(x:ℤ)+1) (2*(y:ℤ)+1) ≤ 150 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [casillas,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : y=n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

variable {a b d e : ℤ}

theorem hueco_mod (ha : a%16=b%16) (hd : d%16=e%16) : hueco a d=hueco b e := by
  have h2 : d%2=e%2 := by omega
  have h4 : d%4=e%4 := by omega
  have h8 : d%8=e%8 := by omega
  simp only [hueco,ha,hd,h2,h4,h8]

theorem hdiv {m : ℤ} {x y : ℤ} (hu : x%(2*m)=y%(2*m)) : x/2%m=y/2%m := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp (show Int.ModEq (2*m) x y from hu)
  rw [mul_assoc] at ht
  have hxy : y=x+2*(m*t) := by omega
  rw [hxy,Int.add_mul_ediv_left _ _ (by decide),Int.add_mul_emod_self_left]

theorem pasodiv {m : ℤ} (hd : d%(2*m)=e%(2*m)) :
    (3*d+1)/2%m=(3*e+1)/2%m :=
  hdiv (Int.ModEq.add (Int.ModEq.mul_left 3 hd) (Int.ModEq.refl 1))

theorem pasa_mod (ha : a%32=b%32) (hd : d%32=e%32) : pasa a d=pasa b e := by
  unfold pasa
  exact congrArg₂ (·+·) (hueco_mod (by omega) (by omega)) (hueco_mod (by omega) (pasodiv hd))

def ModuloJ (n : ℕ) (m : ℤ) :=
  ∀ {a b d e : ℤ}, a%m=b%m → d%m=e%m → J a n d=J b n e

theorem desde_cero : ModuloJ 0 32 := by
  intro a b d e ha hd
  rw [J,J,show d%2=e%2 by omega,pasa_mod ha hd]

theorem siguiente {n : ℕ} {m : ℤ} (hm : 32 ∣ m) (h : ModuloJ n m) :
    ModuloJ (n+1) (2*m) := by
  intro a b d e ha hd
  have ha' : a%m=b%m := Int.ModEq.of_dvd (dvd_mul_left _ _) ha
  have hb : a%32=b%32 := Int.ModEq.of_dvd hm ha'
  have he : d%32=e%32 := Int.ModEq.of_dvd (dvd_trans hm (dvd_mul_left _ _)) hd
  have h1 : (3*d+1-3*a)%(2*m)=(3*e+1-3*b)%(2*m) :=
    Int.ModEq.sub (Int.ModEq.add (Int.ModEq.mul_left 3 hd) (Int.ModEq.refl 1))
      (Int.ModEq.mul_left 3 ha)
  rw [J,J,show d%2=e%2 by omega,pasa_mod hb he,h ha' (hdiv hd),h ha' (hdiv h1)]

theorem tabla_mod (ha : a%1024=b%1024) (hd : d%1024=e%1024) : paso a d=paso b e := by
  have h1 : ModuloJ 1 64 := siguiente (by decide) desde_cero
  have h2 : ModuloJ 2 128 := siguiente (by decide) h1
  have h3 : ModuloJ 3 256 := siguiente (by decide) h2
  have h4 : ModuloJ 4 512 := siguiente (by decide) h3
  unfold paso
  exact congrArg₂ (·+·) (h4 (by omega) (by omega)) (h4 (by omega) (pasodiv hd))

theorem cota_tabla (ha : a%8=1) (hd : d%2=1) : paso a d ≤ 150 := by
  let x := (a%1024).toNat/8
  let y := (d%1024).toNat/2
  have hx : x<128 := by unfold x; omega
  have hy : y<512 := by unfold y; omega
  have he : a%1024=(8*(x:ℤ)+1)%1024 := by unfold x; omega
  have hf : d%1024=(2*(y:ℤ)+1)%1024 := by unfold y; omega
  rw [tabla_mod he hf]
  exact lee_casilla (lee_fila tabla hx) hy

#print axioms hueco_mod
#print axioms siguiente
#print axioms tabla_mod
#print axioms cota_tabla
end TresPistas
