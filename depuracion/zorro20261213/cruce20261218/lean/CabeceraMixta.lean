import TodosLosRestos

/-!
  Extensión de Header.Full a un módulo auxiliar cualquiera coprimo
  con seis. La longitud y el peso no dependen del numerador solicitado.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}

def Completa (m P D R : ℕ) :=
  ∀ y, ¬3 ∣ y → ∃ w : BWord, w.length=D ∧ ones w=R ∧
    numerator w ≡ y [MOD m] ∧ numerator w ≡ y [MOD 3^(P+R)]

theorem libre (h : Espacio m j t L) (hu : Nat.Coprime 3 m)
    (hx : x ≡ semilla (j+1) [MOD 3^(j+1)]) :
    ∃ w : BWord, w.length=(j+m)*L ∧ ones w=j+m ∧
      numerator w ≡ x [MOD m] ∧ numerator w ≡ x [MOD 3^(j+m+(j+1))] := by
  have hm := h.positivo
  have hc := cubre h hu (m-1)
  rw [Nat.sub_add_cancel hm,min_self,show j+1+(m-1)=j+m by omega] at hc
  have he : lados m j L (j+m)=range m :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_range];exact hc)
  have hv : x%m ∈ lados m j L (j+m) := he.symm ▸ mem_range.mpr (Nat.mod_lt _ hm)
  obtain ⟨_,a,ha,hb,hz⟩ := mem_filter.mp hv
  exact hz x ((Nat.mod_modEq ..).symm.trans ha) (hx.trans hb.symm)

theorem acolchar (w : BWord) (h : w.length+e≤D) :
    ∃ v : BWord, v.length=D ∧ ones v=ones w ∧ numerator v=2^e*numerator w := by
  let k := D-(w.length+e)
  let v := (List.replicate k false ++ w) ++ List.replicate e false
  refine ⟨v,?_,?_,?_⟩
  · simp only [v,List.length_append,List.length_replicate,k];omega
  · simp [v,ones,peso_ceros]
  rw [show v=(List.replicate k false ++ w) ++ List.replicate e false from rfl,
    Joined.append_value,Joined.append_value,ceros,ceros,List.length_replicate]
  simp [ones,peso_ceros]

theorem cabecera (h : Espacio m j t L) (hu : Nat.Coprime 3 m)
    (hp : P≤j+1) (hd : (j+m)*L+2*3^j≤D) : Completa m P D (j+m) := by
  intro y hy
  obtain ⟨e,he,hy'⟩ := vuelta _ _ (semilla_unidad j) hy j
  have hm := h.positivo
  have hc := (h.dos.mul_right ((show Nat.Coprime 2 3 by decide).pow_right (j+m+(j+1)))).pow_left e
  obtain ⟨z,hz⟩ := lineal (by positivity) hc 0 y
  rw [add_zero] at hz
  have hx : z ≡ semilla (j+1) [MOD 3^(j+1)] := by
    have hh := hz.of_mul_left _
    rw [mul_comm] at hy'
    exact Nat.ModEq.cancel_left_of_coprime
      (((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _)
      ((hh.of_dvd (pow_dvd_pow _ (by omega))).trans hy'.symm)
  obtain ⟨w,hw,ho,h1,h2⟩ := libre h hu hx
  obtain ⟨v,hv,hv',ha⟩ := acolchar (D:=D) (e:=e) w (by omega)
  refine ⟨v,hv,hv'.trans ho,?_⟩
  rw [ha]
  exact ⟨((h1.mul_left _).trans (hz.of_mul_right _)),
    ((h2.mul_left _).trans (hz.of_mul_left _)).of_dvd (pow_dvd_pow _ (by omega))⟩

#print axioms libre
#print axioms acolchar
#print axioms cabecera
end
end Destino
