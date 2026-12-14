/- Dos recorridos de T pueden empezar en enteros cualesquiera.
   Un corte cuenta las a coincidencias y la discrepancia que las sigue. -/
import ErrorMovil
import PlazoDesacuerdos
namespace Camaleonas.Doble
open Salidas TresUnos
variable {a b x y : ℕ}

def salir (a x : ℕ) := iterar (a+1) x

theorem salida (a x : ℕ) : salir a x = T (iterar a x) := by rw [salir,sumar]; rfl

structure Corte (a x y : ℕ) : Prop where
  comunes : desacuerdos a x y=0
  difieren : iterar a x%2≠iterar a y%2

theorem Corte.invertir (h : Corte a x y) : Corte a y x := by
  refine ⟨?_,Ne.symm h.difieren⟩
  have hu := h.comunes
  unfold desacuerdos at *
  omega

theorem divisible (h : desacuerdos a x y=0) : (2:ℤ)^a ∣ (x:ℤ)-y := by
  have hd := Int.dvd_mul_right ((2:ℤ)^a) ((iterar a x:ℤ)-iterar a y)
  rw [sin_discrepar h,←Int.natAbs_dvd_natAbs,Int.natAbs_mul,
    Int.natAbs_pow,Int.natAbs_pow] at hd
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact (Nat.Coprime.pow a (peso a x) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left hd

theorem Corte.cociente (h : Corte a x y) :
    ∃ u : ℤ, (x:ℤ)-y=2^a*u ∧ (iterar a x:ℤ)-iterar a y=3^peso a x*u ∧ Odd u := by
  obtain ⟨u,hu⟩ := divisible h.comunes
  have hd := sin_discrepar h.comunes
  rw [hu,mul_left_comm] at hd
  have he := mul_left_cancel₀ (by positivity : (2:ℤ)^a≠0) hd
  refine ⟨u,hu,he,?_⟩
  by_contra! hp
  have hv : Even u := by rw [Int.odd_iff] at hp; rw [Int.even_iff]; omega
  have ht := hv.mul_left ((3:ℤ)^peso a x)
  rw [←he,Int.even_iff] at ht
  have := h.difieren
  omega

theorem Corte.longitud (h : Corte a x y) (hx : x<2^b) (hy : y<2^b) : a<b := by
  by_contra! hl
  have ht := Nat.pow_le_pow_right (by decide : 0<2) hl
  have hz := igualdad_inicial (hx.trans_le ht) (hy.trans_le ht) h.comunes
  exact h.difieren (by rw [hz])

theorem resto_comun (h : desacuerdos b x y=0) :
    ∃ z : ℤ, z.natAbs ≤ 3^b ∧
      2^b*(iterar b x:ℤ)=3^peso b x*(x:ℤ)+z ∧
      2^b*(iterar b y:ℤ)=3^peso b x*(y:ℤ)+z := by
  refine ⟨_,Movil.resto b x,?_,?_⟩
  · unfold Movil.salto Movil.divisor
    ring
  · unfold Movil.salto Movil.divisor
    linear_combination -sin_discrepar h

#print axioms Corte.cociente
#print axioms resto_comun
end Camaleonas.Doble
