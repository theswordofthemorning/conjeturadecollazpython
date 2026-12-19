import DosRelojes

/-! Una sola excepción para todos los colores conservados por encima
  de una cota móvil. Coincidencias libres en ambos relojes. -/
namespace Escalas
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power RelojesLibres Auditoria Ritmo
open scoped Classical
noncomputable section
variable {a b c d u x y h k H i j : ℕ} {S : Finset ℕ}
open Filter Topology Fuse Fuse.Linear TresPistas
variable {ε : ℝ} {f : ℕ → ℕ} {p q : Pt}
variable {D : ℝ} {s t m : ℕ} {P : ℕ → Prop}
open CollatzLocal.Narrow.TailDensity

def lista (u : ℕ) := Listas.formas (rango u)
def borde (u : ℕ) := Listas.frontera (rango u)
def cota (u : ℕ) := ⌊Real.exp (49*margenLista u)⌋₊

structure Regular (u : ℕ) : Prop where
  pos : 0<u
  afines : cumple u
  inicio : Temprano (margenLista u) u (rango u+1)
  dos : TresPistas.dos (lista u) (rango u) u
  salta : ∀ p ∈ lista u, ∀ q ∈ lista u,
    juntas (rango u) u p q ∨ Franja.Lejanas (borde u) (rango u) u p q

theorem crece_cota : Tendsto cota atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [(RelojesLibres.crece.comp RelojesLibres.crece).eventually (eventually_ge_atTop n)] with u hu
  have hh : n≤paso u := by
    change n ≤ rango (rango u) at hu
    unfold paso bitsLista; omega
  apply Nat.le_floor
  have ha : (n:ℝ)≤paso u := by exact_mod_cast hh
  unfold margenLista
  linarith only [ha,cubre_coste (paso u) u,Real.add_one_le_exp (49*E (paso u) u),
    Nat.cast_nonneg (α:=ℝ) (paso u)]

theorem cabida : ∀ᶠ u : ℕ in atTop, Temprano (margenLista u) u (rango u+1) := by
  filter_upwards [incluye corta (by norm_num : (0:ℝ)<1/2),eventually_gt_atTop (0:ℕ)]
    with u hh hu
  have hi : 2*Power.drop ≤ Real.log 2 := by linarith only [drop_range.2,Real.log_two_gt_d9]
  unfold Temprano margenLista paso
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hh,superior hu,mul_le_mul_of_nonneg_left hi
    (Nat.cast_nonneg (α:=ℝ) (rango u)),cubre_coste (bitsLista (rango u)) u,
    Nat.cast_nonneg (α:=ℝ) (bitsLista (rango u)),drop_range.2]

theorem generales : Summable (costeQ (fun u => ¬Regular u)) := by
  refine RelojesLibres.eventual ?_ (Fibras.serie_union cubiertas
    (Listas.creciente_fuerte (by decide : 0<1)))
  filter_upwards [cabida,eventually_gt_atTop (0:ℕ)] with u hh hu
  intro h
  by_contra! e
  have hd := e.2
  unfold Listas.distancia plazo at hd
  simp only [Nat.div_one] at hd
  exact h ⟨hu,e.1,hh,hd.1,hd.2⟩

theorem Regular.puede (h : Regular u) (hp : p ∈ lista u) : Cabe (margenLista u) u p :=
  abarca h.afines h.pos hp

theorem Regular.doble (h : Regular u) (hp : p ∈ lista u) (hq : q ∈ lista u)
    (hk : Temprano (margenLista u) u (k+1)) : Acuerdo k u p q :=
  acuerdo (h.puede hp) (h.puede hq) hk

theorem Regular.prueba (h : Regular u) (hp : p ∈ lista u) :
    Passage (2^(120*paso u)) (lift p u) (margenLista u) := by
  rw [lift,Nat.add_comm]
  exact perfil h.afines (admite_lista h.pos) (lista_coef hp)

theorem a_salvo (hp : Cabe D u p) (hi : Temprano D u i) :
    ⌊Real.exp (49*D)⌋₊ ≤ advance (lift p u) i := by
  have hg : Reserva D (3^p.1) p.2 u (lift p u) := hp
  have hh := abs_le.mp (hg.camino hi i le_rfl).1
  have hx : (0:ℝ) < advance (lift p u) i := by exact_mod_cast positive hg.perfil.1 i
  have he := (Real.le_log_iff_exp_le hx).mp (show 49*D ≤ Real.log (advance (lift p u) i)
    by unfold Temprano at hi;linarith only [hi,hh,hg.compara.1])
  exact_mod_cast (Nat.floor_le (Real.exp_pos (49*D)).le).trans he

theorem Regular.color (h : Regular u) (hf : After m P) (hm : m ≤ cota u)
    (hp : p ∈ lista u) (hi : Temprano (margenLista u) u i) :
    P (advance (lift p u) i) ↔ P (lift p u) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hl := RelojesLibres.hasta hi (Nat.le_succ _)
    rw [Slide.add]
    exact (hf _ (hm.trans (a_salvo (h.puede hp) hl))).trans (ih hl)

end
#print axioms crece_cota
#print axioms cabida
#print axioms generales
#print axioms Regular.doble
#print axioms Regular.prueba
#print axioms a_salvo
#print axioms Regular.color
end Escalas
