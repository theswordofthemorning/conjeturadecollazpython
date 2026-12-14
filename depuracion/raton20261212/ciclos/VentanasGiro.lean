/- Tramos no solapados en el círculo de tiempos de una vuelta.
   El desplazamiento puede saltar más de una fila. -/
import PlazoGiros
namespace Camaleonas
open Salidas Finset

variable {n x y h a L : ℕ}

theorem fase_modulo (hv : iterar n x=x) (i : ℕ) : iterar (i%n) x=iterar i x := by
  have he : iterar (n*(i/n)+i%n) x=iterar i x := by rw [add_comm,Nat.mod_add_div]
  rwa [sumar,PasoGiro.vueltas hv] at he

theorem girar_sin_tope (hr : Rotacion n x y) (i : ℕ) :
    Rotacion n (iterar i x) (iterar i y) ∧
    desacuerdos n (iterar i x) (iterar i y)=desacuerdos n x y := by
  have ht := girar_par hr (i%n) (Nat.mod_lt _ hr.longitud).le
  rwa [fase_modulo hr.vuelta,fase_modulo (vuelta_rotada hr)] at ht

theorem Rotacion.inversa (hr : Rotacion n x y) : Rotacion n y x := by
  obtain ⟨i,hi⟩ := hr.giro
  refine ⟨hr.longitud,vuelta_rotada hr,⟨n-i%n,?_⟩,hr.distinta.symm⟩
  rw [←hi,←fase_modulo hr.vuelta i,←sumar,Nat.add_sub_of_le (Nat.mod_lt _ hr.longitud).le,hr.vuelta]

theorem desacuerdos_sim (n x y : ℕ) : desacuerdos n x y=desacuerdos n y x := by
  unfold desacuerdos
  omega

def Separados (n h a L : ℕ) := L≤n ∧
  ∀ t, 0<t → t<a → L≤t*h%n ∧ t*h%n+L≤n

theorem Separados.inyectiva (he : Separados n h a L) :
    Set.InjOn (fun p : ℕ × ℕ => (p.1*h+p.2)%n) ↑(range a ×ˢ range L) := by
  have orden {i j u v : ℕ} (hj : j<a) (hu : u<L) (hv : v<L)
      (eq : (i*h+u)%n=(j*h+v)%n) : j ≤ i := by
    by_contra! hij
    obtain ⟨h1,h2⟩ := he.2 (j-i) (by omega) (by omega)
    have ht : u ≡ (j-i)*h+v [MOD n] := by
      apply Nat.ModEq.add_left_cancel' (i*h)
      rw [←add_assoc,←add_mul,Nat.add_sub_of_le hij.le]
      exact eq
    unfold Nat.ModEq at ht
    rw [Nat.mod_eq_of_lt (hu.trans_le he.1),←Nat.mod_add_mod,
      Nat.mod_eq_of_lt (show (j-i)*h%n+v<n by omega)] at ht
    omega
  rintro ⟨i,u⟩ hi ⟨j,v⟩ hj eq
  simp only [mem_coe,mem_product,mem_range] at hi hj
  have hij : i=j := le_antisymm (orden hi.1 hj.2 hi.2 eq.symm) (orden hj.1 hi.2 hj.2 eq)
  subst j
  have huv := Nat.ModEq.add_left_cancel' (i*h) (show i*h+u ≡ i*h+v [MOD n] from eq)
  exact Prod.ext rfl (huv.eq_of_lt_of_lt (hi.2.trans_le he.1) (hj.2.trans_le he.1))

theorem suma_ventanas (hr : Rotacion n x y) (he : Separados n h a L) :
    ∑ i ∈ range a, desacuerdos L (iterar (i*h) x) (iterar (i*h) y) ≤ desacuerdos n x y := by
  let f := fun j => if iterar j x%2=iterar j y%2 then (0:ℕ) else 1
  let g := fun p : ℕ × ℕ => (p.1*h+p.2)%n
  have hs : (range a ×ˢ range L).image g ⊆ range n := by
    intro j hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mod_lt _ hr.longitud)
  have hu := sum_le_sum_of_subset (f:=f) hs
  rw [sum_image he.inyectiva,sum_product] at hu
  simp only [cantidad_desacuerdos,←sumar]
  simpa only [f,g,fase_modulo hr.vuelta,fase_modulo (vuelta_rotada hr)] using hu

theorem Separados.por_orden {g r u : ℕ} (hr : 0<r) (hu : r.Coprime u) :
    Separados (g*r) (g*u) r g := by
  refine ⟨by simpa using Nat.mul_le_mul_left g hr,?_⟩
  intro t ht htr
  have h0 : 0<t*u%r := by
    by_contra! hh
    have hd := hu.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero hh))
    exact (Nat.not_le_of_lt htr) (Nat.le_of_dvd ht hd)
  rw [←mul_assoc,mul_comm t g,mul_assoc,Nat.mul_mod_mul_left]
  constructor
  · simpa using Nat.mul_le_mul_left g h0
  · rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left g (Nat.mod_lt _ hr)

#print axioms Separados.inyectiva
#print axioms suma_ventanas
#print axioms Separados.por_orden
end Camaleonas
