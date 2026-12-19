import LecturaFinita
import UmbralCorto

/-!
  El mínimo m de una clase es impar. O bien es ya una unidad módulo
  tres, o bien C² m lo es y es impar. La segunda fecha del buscador
  puede limitarse a dos, independientemente del tamaño de m.
-/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}
variable {C i d u z : ℕ} {U V F : ℕ → Prop}
open Auditoria Auditoria.Arbol Filter Topology
open CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open CollatzLocal.Power
local notation "ℓ" => Ritmo.rango
variable {L M : ℕ} {ρ ε π : ℝ}
variable {H X T D : ℕ}
open CollatzLocal.Ceiling
variable {B : ℕ}
local notation "clk" => CollatzLocal.Power.clock
open CollatzPosDens Raices IgualdadIdentitaria Ratón.Tronco
set_option exponentiation.threshold 1000000

theorem antecesor (hm : Minimo m) (hx : 0<u) (hc : collatz^[j] m = collatz^[k] u) :
    m≤u := hm.2 u hx (identicos.mpr ⟨j,k,hc⟩)

theorem impar_min (hm : Minimo m) : Odd m := by
  have h := antecesor (u:=collatz m) (j:=1) (k:=0) hm (positivo_c hm.1 1) rfl
  have hp := hm.1
  unfold collatz at h
  rw [Nat.odd_iff]
  split at h <;> omega

theorem impar_dos (hm : Minimo m) (hd : 3 ∣ m) : Odd (collatz^[2] m) := by
  have hp := hm.1
  have ho := impar_min hm
  have hq : m≤collatz^[3] m :=
    antecesor (j:=3) (k:=0) hm (positivo_c hp 3) rfl
  change m ≤ collatz (collatz (collatz m)) at hq
  change Odd (collatz (collatz m))
  rw [collatz_of_odd ho] at hq ⊢
  have he : collatz (3*m+1) = (3*m+1)/2 := by
    rw [collatz,ite_eq_left (by have := Nat.odd_iff.mp ho;omega : (3*m+1)%2=0)]
  rw [he] at hq ⊢
  rw [Nat.odd_iff]
  unfold collatz at hq
  split at hq <;> omega

theorem proxima (hm : Minimo m) :
    ∃ a, Odd a ∧ ¬3 ∣ a ∧ a≤rim m ∧ ∃ s≤2, collatz^[s] m=a := by
  have hp := hm.1
  by_cases hd : 3 ∣ m
  · have ho := impar_min hm
    refine ⟨_,impar_dos hm hd,odd_stays_unit ho 1,?_,2,le_rfl,rfl⟩
    change collatz (collatz m) ≤ _
    rw [collatz_of_odd ho,collatz,ite_eq_left (by have := Nat.odd_iff.mp ho;omega :
      (3*m+1)%2=0)]
    rfl
  exact ⟨m,impar_min hm,hd,by unfold rim;omega,0,by decide,rfl⟩

theorem base_sitio (hm : Minimo m) (hu : a≤rim m) (hs : collatz^[j] m=a) :
    Piso a := by
  intro y hy i he
  have h := antecesor hm hy (hs.trans he.symm)
  clear * - h hu
  unfold rim at hu
  omega

def Encuentra (ρ : ℝ) (a u : ℕ) :=
  a≤u ∧ ReachWithin collatz a u ⌊ρ*Real.log ((u:ℝ)/a)⌋₊

theorem lectura_dos (hm : Minimo m) (hs : j≤2) (ha : 0<a) (he : collatz^[j] m=a)
    (hd : m<2^(19+d)) (hb : 2≤k) (h : Encuentra 10.42819 a z) :
    Lector.leer z (Lector.largo z) k d=m := by
  obtain ⟨hw,t,ht,hq⟩ := h
  exact Lector.coincide hm (Lector.lectura.mpr ⟨Letras.necesario hm hd,hm.1,t,
    ht.trans (reloj_largo ha hw),j,hs.trans hb,hq.trans he.symm⟩)

end
#print axioms impar_min
#print axioms impar_dos
#print axioms proxima
#print axioms base_sitio
#print axioms lectura_dos
end Longitud
