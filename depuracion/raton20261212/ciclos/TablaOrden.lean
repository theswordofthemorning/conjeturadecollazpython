/- Corolarios numéricos con aritmética natural verificada en el núcleo. -/
import CotaOrden
namespace Camaleonas
open Salidas
variable {n x h g r u : ℕ}

def Localizaciones (n x h : ℕ) : Prop :=
  (desacuerdos n x (iterar h x)≤82 → Retorno n h 82 2) ∧
  (desacuerdos n x (iterar h x)≤100 → Retorno n h 100 2) ∧
  (desacuerdos n x (iterar h x)≤160 → Retorno n h 160 3) ∧
  (desacuerdos n x (iterar h x)≤200 → Retorno n h 200 4) ∧
  (desacuerdos n x (iterar h x)≤236 → Retorno n h 236 5) ∧
  (desacuerdos n x (iterar h x)≤262 → Retorno n h 262 5) ∧
  (desacuerdos n x (iterar h x)≤500 → Retorno n h 500 10) ∧
  (desacuerdos n x (iterar h x)≤1000 → Retorno n h 1000 24) ∧
  (desacuerdos n x (iterar h x)≤5000 → Retorno n h 5000 209) ∧
  (desacuerdos n x (iterar h x)≤10000 → Retorno n h 10000 715)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem localizar_giros (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) : Localizaciones n x h := by
  have hr := hc.rotacion hh ht
  exact ⟨fun hs => localizar hV hR hc hr rfl escala_57 hs (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hs => localizar hV hR hc hr rfl escala_57 hs (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hs => localizar hV hR hc hr rfl escala_57 hs (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hs => localizar hV hR hc hr rfl escala_57 hs (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hs => localizar hV hR hc hr rfl escala_57 hs (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hs => localizar hV hR hc hr rfl escala_57 hs (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hs => localizar hV hR hc hr rfl escala_57 hs (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hs => localizar hV hR hc hr rfl escala_53 hs (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hs => localizar hV hR hc hr rfl escala_49 hs (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hs => localizar hV hR hc hr rfl escala_46 hs (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)⟩

theorem extremos_cien (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤100) :
    min h (n-h) < 15*(n.log2+1)+4080 := by
  obtain ⟨t,k,ht0,ht2,hk⟩ := (localizar_giros hV hR hc hh ht).2.1 hs
  have he : t=1 := by omega
  rw [he] at hk
  change 1*h<k*n+(15*(n.log2+1)+4080) ∧ k*n<1*h+(15*(n.log2+1)+4080) at hk
  by_cases h0 : k=0
  · rw [h0,zero_mul] at hk
    omega
  have hv := Nat.mul_le_mul_right n (show 1≤k by omega)
  omega

def TablaOrden (g r u x : ℕ) : Prop :=
  (r≤4 → CotaOrden g r u x 66) ∧
  (r≤5 → CotaOrden g r u x 65) ∧
  (r≤6 → CotaOrden g r u x 64) ∧
  (r≤8 → CotaOrden g r u x 62) ∧
  (r≤10 → CotaOrden g r u x 60) ∧
  (r≤12 → CotaOrden g r u x 59) ∧
  (r≤16 → CotaOrden g r u x 53) ∧
  (r≤20 → CotaOrden g r u x 52) ∧
  (r≤24 → CotaOrden g r u x 51) ∧
  (r≤32 → CotaOrden g r u x 43) ∧
  (r≤64 → CotaOrden g r u x 39) ∧
  (r≤128 → CotaOrden g r u x 35) ∧
  (r≤160 → CotaOrden g r u x 33) ∧
  (r≤256 → CotaOrden g r u x 26) ∧
  (r≤512 → CotaOrden g r u x 20) ∧
  (r≤1024 → CotaOrden g r u x 15) ∧
  (r≤2048 → CotaOrden g r u x 11) ∧
  (r≤4096 → CotaOrden g r u x 6) ∧
  (r≤8192 → CotaOrden g r u x 3) ∧
  (r≤16384 → CotaOrden g r u x 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem tabla_orden (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio (g*r) x)
    (hu : 0<u) (hur : u<r) (hcop : r.Coprime u) : TablaOrden g r u x := by
  exact ⟨fun hra => por_orden hV hR hc hu hur hcop escala_57 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_57 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_57 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_57 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_56 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_56 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_53 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_53 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_53 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_49 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_49 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_49 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_49 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_46 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_46 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_44 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_44 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_42 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_42 hra
      (by decide) (by decide +kernel) (by decide +kernel),
    fun hra => por_orden hV hR hc hu hur hcop escala_44 hra
      (by decide) (by decide +kernel) (by decide +kernel)⟩

#print Localizaciones
#print TablaOrden
#check extremos_cien
#print axioms localizar_giros
#print axioms extremos_cien
#print axioms tabla_orden
end Camaleonas
