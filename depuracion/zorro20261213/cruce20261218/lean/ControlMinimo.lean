import PrecioDirecto

/-!
  El lector usa una sola profundidad d para todos los candidatos ≤X.
  La cota de cada respuesta depende del valor que se lee, de modo que
  también se pueden descartar de una vez intervalos de esa familia.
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

def dos (d z : ℕ) := Lector.leer z (Lector.largo z) 2 d

def Prueba (X d N M b : ℕ) :=
  X<2^(19+d) ∧ techoP (rim X)≤N ∧ Hasta (freno (rim X)) (costeP (rim X)) N M b

theorem hay_prueba (hM : 0<M) (h : X<2^(19+d)) (hn : techoP (rim X) ≤ N)
    (hl : (2*max M b)^grado (freno (rim X)) (costeP (rim X)) ≤ N) :
    Prueba X d N M b := ⟨h,hn,hasta_potencia hM hl⟩

theorem menor_techo : Monotone techoP := fun _ _ h => Nat.mul_le_mul_left _ h
theorem menor_precio : Monotone costeP := fun _ _ h => Nat.mul_le_mul_left _ h
theorem arriba : Monotone rim := by
  intro x y h
  unfold rim
  omega

theorem ancho {A E : ℕ} (h : N≤2*A*E) (ha : A≤H) : N≤2*H*E :=
  h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha))

theorem Prueba.minimo (h : Prueba X d N M b) (datos : Datos) (hm : Minimo m) (hx : m≤X) :
    N ≤ 2*costeP (rim m)*cantidadAP (fun z => dos d z=m) N M b := by
  obtain ⟨hd,hn,hs⟩ := h
  obtain ⟨a,ho,ha,hu,j,hj,he⟩ := proxima hm
  have ht := hu.trans (arriba hx)
  have hv := directa datos ho ha (base_sitio hm hu he)
    ((menor_techo ht).trans hn) (hs.mono (freno_mono ht) (menor_precio ht))
  exact (ancho hv (menor_precio hu)).trans (Nat.mul_le_mul_left _
    (amplia fun _ hv' => lectura_dos hm hj ho.pos he (hx.trans_lt hd) le_rfl hv'))

theorem Prueba.minimo_padre (h : Prueba X d N M b) (datos : Datos)
    (hm : Minimo m) (hx : m≤X) (hr : m%MF=r) :
    N ≤ 2*costeP (rim m)*cantidadAP (fun z => dos d z%MF=r) N M b :=
  (h.minimo datos hm hx).trans (Nat.mul_le_mul_left _ (amplia
    fun _ he => (congrArg (· % MF) he).trans hr))

theorem Prueba.retirar (h : Prueba X d N M b) (datos : Datos) (hr : r∈padres)
    (hc : 2*costeP (rim X)*cantidadAP (fun z => dos d z%MF=r) N M b<N) :
    ∀ t, Progresion MF r t ≤ X → Menor (Progresion MF r t) := by
  intro t ht
  by_contra hn
  have hp : 0<Progresion MF r t := by
    have hv := (en_rango hr).1;clear * - hv;unfold Progresion;omega
  have hu : Progresion MF r t%MF=r := by
    rw [Progresion,Nat.mul_add_mod,Nat.mod_eq_of_lt (en_rango hr).2]
  exact hc.not_ge (ancho (h.minimo_padre datos ((sin_menor hp).mpr hn) ht hu)
    (menor_precio (arriba ht)))

theorem Prueba.unidad (h : Prueba X d N M b) (datos : Datos)
    (hc : 2*costeP (rim X)*cantidadAP (fun z => dos d z≠1) N M b<N) :
    ∀ x, 0<x → x≤X → LlegaA1 x := by
  intro x hx he
  obtain ⟨u,hm,hu,hx'⟩ := Raices.existe hx
  rw [llega_a_1_iff]
  by_cases he' : u=1
  · rwa [he'] at hu
  have hh : ∀ z, dos d z=u → dos d z≠1 := fun _ h1 h2 => he' (h1.symm.trans h2)
  have hh' := ancho (h.minimo datos hm (hx'.trans he)) (menor_precio (arriba (hx'.trans he)))
  exact (hc.not_ge (hh'.trans (Nat.mul_le_mul_left _ (amplia hh)))).elim

end
#print axioms hay_prueba
#print axioms Prueba.minimo
#print axioms Prueba.minimo_padre
#print axioms Prueba.retirar
#print axioms Prueba.unidad
end Longitud
