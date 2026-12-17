/- La misma marca tiene un único primer regreso. Las familias
   cuyos plazos difieren en ocho pasos no se superponen. -/
import RegresoMarcas
namespace RegresoRapido
open Salidas PalabrasExcursion
variable {Y M X z x y k i j l r : Nat}

def Banda (Y z k : Nat) := iterar k z≤Y ∧ ∀ i, i+8≤k → Y<iterar i z

theorem dosPesos (a : x≤X) (b : 2^j≤X) (c : M<iterar j x)
    (d : iterar k (iterar j x)≤Y) :
    2^j*M<3^(cuenta j x)*(2*X) ∧ 3^(cuenta k (iterar j x))*M≤2^k*Y := by
  constructor
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt c))
      (Nat.lt_of_lt_of_le (RetornoExcursion.final j x) (Nat.mul_le_mul_left _ (by omega)))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt c))
    (Nat.le_trans (CapasPrefijos.multiplicador k (iterar j x)) (Nat.mul_le_mul_left _ d))

theorem sufijo (a : i+8≤k) (d : 2*(cuenta k z-cuenta i z)≤k-i-8) :
    256*2^i*3^(cuenta k z)≤2^k*3^(cuenta i z) := by
  let w := cuenta k z-cuenta i z
  have h : 3^(cuenta k z)≤2^(k-i-8)*3^(cuenta i z) := by
    calc
      _ ≤ 3^(w+cuenta i z) := Nat.pow_le_pow_right (by decide) (by unfold w; omega)
      _ = 3^w*3^(cuenta i z) := Nat.pow_add _ _ _
      _ ≤ (2^2)^w*3^(cuenta i z) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ ≤ _ := by
        rw [← Nat.pow_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) d)
  refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
  rw [← Nat.mul_assoc,show (256:Nat)=2^8 by decide,← Nat.pow_add,← Nat.pow_add,
    show 8+i+(k-i-8)=k by omega]
  exact Nat.le_refl _

theorem banda (g : 2^k*Y<192*(3^(cuenta k z)*z))
    (u : 3^(cuenta k z)*(z+2^k)≤2^k*Y)
    (b : ∀ i, i+8≤k → 2*(cuenta k z-cuenta i z)≤k-i-8) : Banda Y z k := by
  refine ⟨Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_of_lt (RetornoExcursion.final k z)) u) (Nat.pow_pos (by decide)),?_⟩
  intro i d
  have h : 2^i*Y<3^(cuenta i z)*z := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    calc
      _ = 2^i*(2^k*Y) := by ac_rfl
      _ < 2^i*(256*(3^(cuenta k z)*z)) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
      _ = (256*2^i*3^(cuenta k z))*z := by ac_rfl
      _ ≤ (2^k*3^(cuenta i z))*z := Nat.mul_le_mul_right _ (sufijo d (b i d))
      _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h (CapasPrefijos.multiplicador i z))

theorem separa (p : Banda Y z k) (q : Banda Y z l) (a : k%8=l%8) : k=l := by
  have u : k+8>l := Nat.lt_of_not_ge (fun t => Nat.not_lt.mpr p.1 (q.2 k t))
  have v : l+8>k := Nat.lt_of_not_ge (fun t => Nat.not_lt.mpr q.1 (p.2 l t))
  omega

theorem inyectiva (p : Banda Y z k) (q : Banda Y z l) (a : k%8=l%8)
    (f : i+k=j+l) (d : AlturaMarcas.Denso i x) (e : AlturaMarcas.Denso j y)
    (w : i=j → cuenta i x=cuenta j y) (s : iterar i x=iterar j y) (m : x%16=y%16) : x=y := by
  have := separa p q a
  have t : i=j := by omega
  subst j
  exact AlturaMarcas.inyectiva d e (w rfl) s m

end RegresoRapido
#print axioms RegresoRapido.dosPesos
#print axioms RegresoRapido.sufijo
#print axioms RegresoRapido.banda
#print axioms RegresoRapido.separa
#print axioms RegresoRapido.inyectiva
