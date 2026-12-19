import AterrizajeMovil
import PadresMoviles

/-!
  Las dos zonas del lector se conservan para cualquier muestra admisible.
  Los relojes dependen del entero en que se leen y la respuesta se refiere
  al mínimo de la clase completa.
-/
namespace Seleccion
open Finset Filter Topology CollatzLocal CollatzLocal.Power CollatzLocal.Narrow.TailDensity
open CollatzLocal.Descent Auditoria Auditoria.Arbol TresPistas
open scoped Classical
noncomputable section
local notation "ℓ" => Ritmo.rango
variable {M N k C x y : ℕ} {U V F : ℕ → Prop} {p : ℝ} {r : ℕ → ℕ}
variable {A : ℕ → ℕ} {R : ℕ → ℕ → ℕ}
open Raices IgualdadIdentitaria Lector
variable {a b d : ℕ → ℕ}

def Admite (V : ℕ → Prop) := ∃ ε : ℝ, 0<ε ∧
  ∀ᶠ j : ℕ in atTop, ∀ᶠ x : ℕ in atTop,
    Lands x (2^(312*j)) (ε*Real.log x) → V x

theorem con_tiempo (ha : Superior a) (hb : Tendsto b atTop atTop) (hd : Tendsto d atTop atTop) :
    Admite (fun x => Acierta x (a x) (b x) (d x)) := by
  obtain ⟨ε,hε,he⟩ := ha
  refine ⟨ε/2,half_pos hε,?_⟩
  apply Eventually.of_forall
  intro j
  let H : ℕ := 2^(312*j)
  obtain ⟨L,hL⟩ := margen H
  have alto := Lector.crece.eventually (eventually_ge_atTop (speed*L/(ε/2)))
  filter_upwards [he,hb.eventually (eventually_ge_atTop L),
    hd.eventually (eventually_ge_atTop H),alto,eventually_gt_atTop (0:ℕ)] with x he hb hd hq hx
  rintro ⟨t,ht,ht',_⟩
  refine hL x _ _ _ t hx hd hb ?_ ht
  have u : speed*L ≤ Real.log x*(ε/2) := (div_le_iff₀ (half_pos hε)).mp hq
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_left _ positiva
  rw [Nat.cast_add,mul_add]
  linarith only [u,(abs_le.mp ht').2,he]

theorem sin_tiempo (ha : Inferior a b d) :
    Admite (fun x => respuesta a b d x = 0) := by
  obtain ⟨ε,hε,he⟩ := ha
  refine ⟨ε/2,half_pos hε,?_⟩
  apply Eventually.of_forall
  intro j
  filter_upwards [he,Lector.crece.eventually (eventually_gt_atTop 0)] with x he ht
  intro h
  refine separa ?_ h
  change 0 < Real.log x at ht
  linarith only [he,mul_pos hε ht]

theorem tarde (ha : Superior a) (hb : Tendsto b atTop atTop) (hd : Tendsto d atTop atTop) :
    Uniforme (fun x => Acierta x (a x) (b x) (d x)) 1 := by
  obtain ⟨_,he,h⟩ := con_tiempo ha hb hd
  exact por_llegada he h

theorem pronto (ha : Inferior a b d) :
    Uniforme (fun x => respuesta a b d x = 0) 1 := by
  obtain ⟨_,he,h⟩ := sin_tiempo ha
  exact por_llegada he h

theorem acerca {P : ℕ → Prop} (hp : Uniforme P 1) (hu : Uniforme U p)
    (he : ∀ x, P x → (U x ↔ V x)) : Uniforme V p := by
  intro A ha R hr
  have hz : Tendsto (tasaElegida A R (fun x => ¬P x)) atTop (𝓝 0) := by
    have h := (hp ha hr).const_sub 1
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (complemento (muestra (A n) (R n) P) hn).symm
  have h1 := (hu ha hr).sub hz
  have h2 := (hu ha hr).add hz
  rw [sub_zero] at h1
  rw [add_zero] at h2
  have h (n : ℕ) : |tasaElegida A R U n - tasaElegida A R V n| ≤
      tasaElegida A R (fun x => ¬P x) n := by
    let g i := A n*i+R n i
    simpa only [tasaElegida,muestra,g,one_mul,add_zero] using!
      cerca (P:=fun i => U (g i)) (Q:=fun i => V (g i)) (R:=fun i => P (g i))
        (fun i => he (g i)) 1 0 n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · exact Eventually.of_forall fun n => sub_le_comm.mp (abs_sub_le_iff.mp (h n)).1
  · exact Eventually.of_forall fun n => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h n)).2

theorem pesos (ha : Superior a) (hb : Tendsto b atTop atTop) (hd : Tendsto d atTop atTop)
    (F : ℕ → Prop) : Uniforme (fun x => F (respuesta a b d x)) (ley F) :=
  acerca (tarde ha hb hd) (todas_las_clases F) fun _ h => mismos F h

theorem total (ha : Superior a) (hb : Tendsto b atTop atTop) (hd : Tendsto d atTop atTop)
    (h : Ligera A) (hr : Elige A R) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, ∀ F : ℕ → Prop,
      |tasaElegida A R (fun x => F (respuesta a b d x)) n - ley F| < ε :=
  Lector.total (f:=fun n i => respuesta a b d (A n*i+R n i))
    (fun F => pesos ha hb hd F h hr) he

theorem enteros (h : Ligera A) (hr : Elige A R) {ε : ℝ} (he : 0<ε) :
    Tendsto (tasaElegida A R (fun x => respuesta breve doble doble x=0)) atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, ∀ F : ℕ → Prop,
      |tasaElegida A R (fun x => F (respuesta largo doble doble x)) n - ley F| < ε :=
  ⟨pronto Lector.antes h hr,total basta crece_doble crece_doble h hr he⟩

end
#print axioms con_tiempo
#print axioms sin_tiempo
#print axioms tarde
#print axioms pronto
#print axioms acerca
#print axioms pesos
#print axioms total
#print axioms enteros
end Seleccion
