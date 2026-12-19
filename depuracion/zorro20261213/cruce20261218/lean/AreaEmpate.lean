import Area

/-!
  Al deshacer un empate se permite reordenar. Se cobra por el diámetro
  anterior. Los dos créditos de un mismo nivel pueden ser diferentes aun
  cuando haya empate de recuento con la tercera partícula.
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Couple Fuse.Steering
variable {p q r u v w : Pt}

theorem reserva_mono : Monotone reserva := by
  apply monotone_nat_of_le_succ
  intro n
  rw [reserva_inc]
  omega

theorem incremento (j : ℕ) : reserva (j+1) ≤ reserva j + 2*j+2 := by
  rw [reserva_inc,aumento]
  omega

theorem peaje_E (k : ℕ) (d : ℤ) :
    32*(reserva (k/2):ℤ) ≤ E k d + 32*(k:ℤ) ∧
    E k d ≤ 32*(reserva (k/2):ℤ) + 320*((k:ℤ)+1) := by
  obtain ⟨j,h|h⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
  · rw [h,E_par,show 2*j/2=j by omega]
    have := limite_par j d
    have := limite_recargo j
    omega
  · rw [h,E_impar,show (2*j+1)/2=j by omega,reloj_impar]
    have hu : J (3^(2*j)) 4 d ≤ 160 := J_le _ _ _
    have := incremento j
    have : reserva j ≤ reserva (j+1) := reserva_mono (Nat.le_succ j)
    split <;> omega

theorem peaje {c : ℕ} (h : gap u v ≤ c+1) :
    campo u v ≤ 32*(reserva (c/2):ℤ)+720*((c:ℤ)+1) := by
  have h1 := reserva_mono (show gap u v/2 ≤ c/2+1 by omega)
  have h2 := incremento (c/2)
  unfold campo
  have h3 := (peaje_E (gap u v) (offset (gap u v) u v)).2
  omega

theorem techo {c : ℕ} (h : u.1 ≤ v.1) (i : v.1 ≤ w.1)
    (hu : gap u w ≤ c+1) (hv : gap u v ≤ 1 ∨ gap v w ≤ 1) :
    area u v w ≤ 96*(reserva (c/2):ℤ) + 6000*((c:ℤ)+1) := by
  rw [producto h i]
  rw [adicion h i] at hu
  have hb := (cota_U (gap u w) (offset (gap u w) u w)).2
  have e : reserva (0/2)=0 := by simp [reserva]
  unfold borde
  rw [mul_assoc]
  rcases hv with hv|hv
  · have hf := peaje (c:=0) hv
    rw [e] at hf
    have hg := peaje (c:=c) (u:=v) (v:=w) (by omega)
    have hz : (gap u v:ℤ)*gap v w ≤ (gap v w:ℤ) := by
      exact_mod_cast ((Nat.mul_le_mul_right _ hv).trans_eq (one_mul _))
    omega
  · have hf := peaje (c:=0) hv
    rw [e] at hf
    have hg := peaje (c:=c) (u:=u) (v:=v) (by omega)
    have hz : (gap u v:ℤ)*gap v w ≤ (gap u v:ℤ) := by
      exact_mod_cast ((Nat.mul_le_mul_left _ hv).trans_eq (mul_one _))
    omega

theorem suelo (h : p.1 ≤ q.1) (i : q.1 ≤ r.1) (he : p.1=q.1 ∨ q.1=r.1) :
    96*(reserva (gap p r/2):ℤ) ≤ area p q r + 96*(gap p r:ℤ) := by
  rw [producto h i,adicion h i]
  have hb : 0 ≤ borde p r := (cota_U _ _).1
  have hu : 32*(reserva (gap p q/2):ℤ) ≤ campo p q + 32*(gap p q:ℤ) := (peaje_E _ _).1
  have hv : 32*(reserva (gap q r/2):ℤ) ≤ campo q r + 32*(gap q r:ℤ) := (peaje_E _ _).1
  rcases he with he|he
  · have hm : gap p q=0 := by unfold gap Nat.dist; omega
    have : 0 ≤ campo p q := cota_E _ _
    rw [hm,zero_add,Nat.cast_zero,mul_zero,zero_mul]
    omega
  have hm : gap q r=0 := by unfold gap Nat.dist; omega
  have : 0 ≤ campo q r := cota_E _ _
  rw [hm,add_zero,Nat.cast_zero,mul_zero]
  omega

theorem salto (h : p.1 ≤ q.1) (i : q.1 ≤ r.1) (he : p.1=q.1 ∨ q.1=r.1)
    (hu : u.1 ≤ v.1) (hv : v.1 ≤ w.1) (hc : gap u w ≤ gap p r+1)
    (hm : gap u v ≤ 1 ∨ gap v w ≤ 1) :
    area u v w ≤ area p q r + 6100*((gap p r:ℤ)+1) := by
  have := techo hu hv hc hm
  have := suelo h i he
  omega

#print axioms peaje_E
#print axioms techo
#print axioms suelo
#print axioms salto
end TresPistas
