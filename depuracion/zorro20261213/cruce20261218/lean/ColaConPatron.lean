import SeparacionSostenida

/-!
  El condicionamiento puede usar las dos ramas y todos los pasos del
  ensayo. En una muestra completa de 2^k valores del parámetro, el
  coste de exigir los dos patrones es como máximo 12/(k+1)^2. Para
  condicionar por el suceso se divide por su frecuencia verdadera.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}
open Fuse.Couple
variable {p q : Pt} {M : ℝ}

def muestra (k : ℕ) (P : ℕ → Prop) :=
  (#{x∈range (2^k) | P x}:ℝ)/2^k

theorem patron_ley (k : ℕ) : Ley k (fun x => ¬Patron k x) (6*(1/((k:ℝ)+1)^2)) := by
  refine ⟨?_,fallo k⟩
  intro n x
  simp only [Patron,not_not,(lector.todas 0 k).1 n x,(impares.todas () k).1 n x,
    (largas_log k).1 n x]

theorem coste_uno (p : Pt) (k c : ℕ) (hw : Odd w) :
    mediaB k (marca (fun x => ¬Patron k (lift p (c+w*x)))) ≤ 6*(1/((k:ℝ)+1)^2) := by
  have e (x : ℕ) : lift p (c+w*x) = lift p c + (3^p.1*w)*x := by unfold lift;ring
  simp_rw [e]
  exact le_trans (((patron_ley k).localiza.gira
    ((Odd.pow (by decide : Odd 3)).mul hw) (lift p c)).le) (fallo k)

def dosBien (k : ℕ) (p q : Pt) (x : ℕ) := Patron k (lift p x) ∧ Patron k (lift q x)

theorem coste_dos (p q : Pt) (k c : ℕ) (hw : Odd w) :
    mediaB k (marca (fun x => ¬dosBien k p q (c+w*x))) ≤ 12/((k:ℝ)+1)^2 := by
  let f := fun p x => marca (fun z => ¬Patron k (lift p (c+w*z))) x
  have hp (p x) : 0≤f p x := by unfold f marca;split <;> norm_num
  have he (x : ℕ) (hx : ¬dosBien k p q (c+w*x)) : 1≤f p x + f q x := by
    rcases not_and_or.mp hx with h|h
    · rw [show f p x=1 by simp [f,marca,h]]
      exact le_add_of_nonneg_right (hp ..)
    rw [show f q x=1 by simp [f,marca,h]]
    exact le_add_of_nonneg_left (hp ..)
  apply le_trans (cobrar (fun x => add_nonneg (hp p x) (hp q x)) he k)
  have ht : mediaB k (fun x => f p x+f q x) = mediaB k (f p)+mediaB k (f q) := by
    simp only [mediaB,sum_add_distrib,add_div]
  rw [ht]
  exact (add_le_add (coste_uno p k c hw) (coste_uno q k c hw)).trans_eq (by ring)

theorem recorta (p q : Pt) (k c : ℕ) (hw : Odd w) (P : ℕ → Prop) :
    mediaB k (marca P) ≤ muestra k (fun x => P x ∧ dosBien k p q (c+w*x)) +
      12/((k:ℝ)+1)^2 := by
  let U := fun x => P x ∧ dosBien k p q (c+w*x)
  let V := fun x => ¬ dosBien k p q (c+w*x)
  have hp (x : ℕ) : 0≤marca U x+marca V x := by
    unfold marca
    split_ifs <;> norm_num
  have he (x : ℕ) (hx : P x) : 1≤marca U x+marca V x := by
    by_cases h : dosBien k p q (c+w*x) <;> simp [U,V,marca,hx,h]
  have ht : mediaB k (fun x => marca U x+marca V x) =
      mediaB k (marca U)+mediaB k (marca V) := by simp only [mediaB,sum_add_distrib,add_div]
  refine (cobrar hp he k).trans ?_
  rw [ht,proporcion U]
  exact add_le_add le_rfl (coste_dos p q k c hw)

theorem sostenida (h : B<gap p q) (hw : Odd w) (c k : ℕ) :
    1 / Real.sqrt (1+3*(k:ℝ)) - 12/((k:ℝ)+1)^2 ≤
      muestra k (fun x => firme p q B k (c+w*x) ∧ dosBien k p q (c+w*x)) := by
  have hp : Local k (marca (firme p q B k)) := by
    intro n x
    have he : firme p q B k (2^k*n+x) ↔ firme p q B k x := by
      have hs (i : ℕ) (hi : i≤k) (p : Pt) : walk i (2^k*n+x) p = walk i x p := by
        rw [show 2^k*n=2^i*(2^(k-i)*n) by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hi],
          periodo]
      exact ⟨fun t i hi => by rw [←hs i hi p,←hs i hi q];exact t i hi,
        fun t i hi => by rw [hs i hi p,hs i hi q];exact t i hi⟩
    exact if_congr he rfl rfl
  apply sub_le_iff_le_add.mpr
  apply le_trans _ (recorta p q k c hw (fun x => firme p q B k (c+w*x)))
  apply le_trans _ (hp.gira hw c).symm.le
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact firme_raiz h k

theorem al_corte (hd : p≠q) (hw : Odd w) (c k : ℕ) :
    1 / Real.sqrt (1+3*(k:ℝ)) - 12/((k:ℝ)+1)^2 ≤
      muestra k (fun x => ¬juntas k (c+w*x) p q ∧ dosBien k p q (c+w*x)) := by
  apply sub_le_iff_le_add.mpr
  apply le_trans _ (recorta p q k c hw (fun x => ¬juntas k (c+w*x) p q))
  have hp : Local k (marca (fun x => ¬juntas k x p q)) := by
    intro n x
    have h : juntas k (2^k*n+x) p q ↔ juntas k x p q := by simp only [juntas,periodo]
    by_cases e : juntas k x p q <;> simp [marca,h,e]
  apply le_trans _ (hp.gira hw c).symm.le
  rw [div_le_iff₀ (by positivity),mul_comm]
  have he : marca (fun x => ¬juntas k x p q) =
      fun x => if walk k x p = walk k x q then 0 else 1 := by
    funext x
    by_cases h : walk k x p = walk k x q <;> simp [marca,juntas,h]
  rw [he]
  exact Parejas.raiz k hd

#print axioms patron_ley
#print axioms coste_uno
#print axioms coste_dos
#print axioms recorta
#print axioms sostenida
#print axioms al_corte
end
end Baile
