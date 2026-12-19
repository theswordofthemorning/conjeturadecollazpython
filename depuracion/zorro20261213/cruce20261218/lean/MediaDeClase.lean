import MediasFuturas

/-!
  Dicotomía para la media de cualquier unión de componentes.
  En el caso no acotado la divergencia es uniforme en las
  progresiones y en los tiempos de observación elegidos.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000
open Longitud Power
variable {L : ℕ}
local notation "ℓ" => Ritmo.rango
variable {V : ℕ → ℕ}
open Auditoria
variable {A R : ℕ → ℕ}

theorem suficiencia (D : ℕ) (h : Subpotencia A R) :
    ∀ᶠ N in atTop, Listo D (A N) (R N) N := by
  let L := max 1 (grado (ℓ (D+1)+2) (precio D))
  have hL : 0<L := lt_of_lt_of_le (by decide : 0<1) (le_max_left ..)
  filter_upwards [h L hL, (crecen hL).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (inicio D),eventually_gt_atTop 0] with N hs hn hD hp
  refine ⟨hD,hp,hs.1,bits L N,hn,hs.2.1,hs.2.2,?_⟩
  exact (Nat.mul_le_mul_right _ (le_max_right 1 _)).trans (Nat.mul_div_le _ _)

def Medias (F : ℕ → Prop) (A R : ℕ → ℕ) :=
  ∃ C : ℕ, ∀ L : ℕ, ∃ N, L ≤ N ∧ ∃ V : ℕ → ℕ, suma F (A N) (R N) N V ≤ C*N

theorem crecen_medias (datos : Datos) (hf : Estable F) (h : ¬Summable (momento F))
    (hs : Subpotencia A R) (C : ℕ) :
    ∀ᶠ N in atTop, ∀ V, C*N < suma F (A N) (R N) N V := by
  let K : ℕ := 2^424739
  obtain ⟨D,S,hc,hS⟩ := incontables (mt soporte_suma h) (K*C+1)
  filter_upwards [suficiencia D hs,eventually_gt_atTop 0] with N hn hp
  intro V
  have hv := limite_inferior datos hf hS hn V
  rw [hc,Nat.mul_comm N] at hv
  have hh := (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (K*C)) hp).trans_le hv
  rw [Nat.mul_assoc] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

theorem medias_iff (datos : Datos) (hf : Estable F) (hs : Subpotencia A R) :
    Medias F A R ↔ Summable (momento F) := by
  constructor
  · rintro ⟨C,hC⟩
    by_contra h
    obtain ⟨L,hL⟩ := eventually_atTop.mp (crecen_medias datos hf h hs C)
    obtain ⟨N,hN,V,hV⟩ := hC L
    exact (hL N hN V).not_ge hV
  intro h
  obtain ⟨D,hD⟩ := (suma_iff datos).mp h
  refine ⟨D,fun N => ⟨N,le_rfl,?_⟩⟩
  obtain ⟨T,hT⟩ := limite_superior hf hD (A N) (R N) N
  exact ⟨_,hT⟩

theorem medias_clase (datos : Datos) (hx : 0<x) (hs : Subpotencia A R) :
    Medias (Identicos x) A R ↔ repite x :=
  (medias_iff datos (fun _ _ he hi => identicos_trans hi (identicos.mpr he)) hs).trans
    (clase datos hx).symm

theorem medias_todas (datos : Datos) (hs : Subpotencia A R) :
    Medias (fun _ => True) A R ↔ FixedBound :=
  (medias_iff datos (fun _ _ _ _ => trivial) hs).trans (todas_acotadas datos).symm

#print axioms suficiencia
#print axioms crecen_medias
#print axioms medias_iff
#print axioms medias_clase
#print axioms medias_todas
end
end Futuro
