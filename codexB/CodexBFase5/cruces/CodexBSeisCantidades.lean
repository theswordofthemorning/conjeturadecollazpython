import CodexBCuentaDeSalidas
import CodexBTablaDeOnce

/- Codex B · Número exacto de residuos que admiten el cruce en
   cada uno de los 6800 padres. -/
namespace CodexBSeisCantidades
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (Padre P)
open CodexBNudoDeV (dentro)
open CodexBUltimoBrazo (V)
open CodexBCincoPuertas (ancho)
open CodexBCuentaDeSalidas (W sufijos pares sale columnas columna clases cabeza)
open CodexBTablaDeOnce (opciones cantidad)
open Finset
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {p q r s : ℕ}
set_option maxRecDepth 50000
set_option maxHeartbeats 2800000

def total (p : ℕ) := match p with
  | 11 => 65280
  | 12 => 130560
  | 13 => 157760
  | 14 => 123760
  | 15 => 63920
  | 16 => 20400
  | _ => 0

theorem suma (l : 11≤p) (u : p≤16) :
    (∑ i ∈ columnas,1360*cantidad p i)=total p := by
  simp [columnas]
  interval_cases p <;> decide +kernel

theorem distinto (l : 11≤p) (u : p≤16) (m : 11≤q) (v : q≤16) (e : total p=total q) :
    p=q := by
  interval_cases p <;> interval_cases q <;> first | rfl | exact absurd e (by decide)

theorem una (l : 11≤p) (u : p≤16) (h : s∈W) :
    #(sufijos p s).toFinset=cantidad p (s%9) := by
  have n : (sufijos p s).Nodup := List.nodup_range.filter _
  rw [List.toFinset_card_of_nodup n,sufijos,show V s%27=3*(s%9)+1 by unfold V;omega]
  rw [←CodexBTablaDeOnce.cuenta l u (columna (clases s h))]
  rfl

theorem exacta (l : 11≤p) (u : p≤16) : #(pares p)=total p := by
  rw [pares,card_sigma,←suma l u,←sum_fiberwise_of_maps_to (g:=fun s=>s%9) clases]
  apply sum_congr rfl
  intro i a
  calc
    _ = ∑ _s ∈ W.filter (fun s=>s%9=i), cantidad p i := by
      apply sum_congr rfl
      intro s b
      obtain ⟨c,d⟩ := mem_filter.mp b
      rw [una l u c,d]
    _ = _ := by rw [sum_const,smul_eq_mul,cabeza a]

theorem por_padre (h : Padre r) : #(sale r)=total (peso 16 r) := by
  obtain ⟨l,u⟩ := ancho (dentro h 0)
  rw [CodexBCuentaDeSalidas.cuenta h,exacta l u]

end CodexBSeisCantidades
#print axioms CodexBSeisCantidades.distinto
#print axioms CodexBSeisCantidades.exacta
#print axioms CodexBSeisCantidades.por_padre
