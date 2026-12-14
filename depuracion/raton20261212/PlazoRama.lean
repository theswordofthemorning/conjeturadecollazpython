/- Un plazo suficiente para que los dos relojes de una rama deban coincidir. -/
import RestoNucleo

namespace PlazoRama
open Salidas Copa SieteRelojes TresUnos PodaM

def Cita (h x y : Nat) := ∃ i j, i≤h ∧ j≤h ∧ iterar i x=iterar j y
def Exito (m d x : Nat) := Apto (m+1) 0 (2*d) x (destino x d)

theorem cert {h p q x y : Nat} (he : Apto h p q x y) : Cita h x y :=
  ⟨h,h,Nat.le_refl _,Nat.le_refl _,he.1⟩

theorem Cita.junta {h x y : Nat} (he : Cita h x y) : Junta x y := by
  obtain ⟨i,j,_,_,hh⟩ := he
  exact ⟨i,j,hh⟩

theorem margen (k x : Nat) :
    3^(peso k x)*x ≤ 2^k*iterar k x ∧
    2^k*iterar k x < 3^(peso k x)*x+3^k := by
  obtain ⟨hl,hu⟩ := intervalo k x
  rw [Nat.mul_add] at hu
  refine ⟨hl,Nat.lt_of_lt_of_le hu (Nat.add_le_add_left ?_ _)⟩
  have hh := Nat.mul_le_mul_left (3^(peso k x))
    (Nat.pow_le_pow_left (by decide : 2≤3) (k-peso k x))
  rwa [← Nat.pow_add,Nat.add_sub_of_le (PruebaM.peso_le k x)] at hh

def coef (h i x : Nat) := 3^(peso i x)*2^(h-i)

theorem limites {h i : Nat} (hi : i≤h) (x : Nat) :
    coef h i x*(4*x+1) ≤ 4*(2^h*iterar i x)+3^h ∧
    4*(2^h*iterar i x) < coef h i x*(4*x+1)+4*3^h := by
  obtain ⟨hl,hu⟩ := margen i x
  have hb : 3^i*2^(h-i)≤3^h := by
    have hh := Nat.mul_le_mul_left (3^i) (Nat.pow_le_pow_left (by decide : 2≤3) (h-i))
    rwa [← Nat.pow_add,Nat.add_sub_of_le hi] at hh
  have hc := Nat.le_trans
    (Nat.mul_le_mul_right (2^(h-i)) (Nat.pow_le_pow_right (by decide : 0<3)
      (PruebaM.peso_le i x))) hb
  have h1 := Nat.mul_le_mul_right (2^(h-i)) hl
  have h2 := Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos (by decide : 0<2) (n:=h-i))
  rw [Nat.mul_right_comm _ x,Nat.mul_right_comm (2^i),← Nat.pow_add,Nat.add_sub_of_le hi] at h1
  rw [Nat.add_mul,Nat.mul_right_comm _ x,Nat.mul_right_comm (2^i),← Nat.pow_add,
      Nat.add_sub_of_le hi] at h2
  unfold coef
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 4]
  omega

theorem separar {a b u v e : Nat} (hu : 5*e≤u)
    (ha : a*u≤v+e ∧ v<a*u+4*e) (hb : b*u≤v+e ∧ v<b*u+4*e) : a=b := by
  rcases Nat.lt_trichotomy a b with h|h|h
  · have := Nat.mul_le_mul_right u (show a+1≤b by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  · exact h
  have := Nat.mul_le_mul_right u (show b+1≤a by omega)
  rw [Nat.add_mul,Nat.one_mul] at this
  omega

theorem forzados {h i j d x : Nat} (hi : i≤h) (hj : j≤h) (hc : 5*3^h≤4*x+1)
    (he : iterar i x=iterar j (destino x d)) :
    i=j ∧ peso i x=2*d+peso j (destino x d) := by
  have hl := limites hi x
  have hr := limites hj (destino x d)
  rw [←he,escala,← Nat.mul_assoc] at hr
  have hh := separar hc hl hr
  unfold coef at hh
  rw [Nat.mul_right_comm _ _ (9^d),show 9^d=3^(2*d) by rw [Nat.pow_mul],
      ← Nat.pow_add] at hh
  have hij := NucleoPositivo.separar_potencias hh
  rw [hij] at hh
  have ht := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hh
  have hp := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq ht)
  have hq := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq ht.symm)
  omega

theorem fisica {m d x : Nat} (hc : 5*3^(m+1)≤4*x+1) :
    Cita (m+1) x (destino x d) ↔ Exito m d x := by
  refine ⟨?_,fun h => cert h⟩
  rintro ⟨i,j,hi,hj,he⟩
  obtain ⟨rfl,_⟩ := forzados hi hj hc he
  have ht := congrArg (iterar (m+1-i)) he
  rw [← sumar,← sumar,Nat.add_sub_of_le hi] at ht
  exact ⟨ht,by rw [Nat.zero_add]; exact (forzados (Nat.le_refl _) (Nat.le_refl _) hc ht).2⟩

#print axioms forzados
#print axioms fisica
end PlazoRama
