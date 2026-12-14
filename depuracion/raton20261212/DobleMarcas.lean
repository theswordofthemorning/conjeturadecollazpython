/- Pasar del recuento a un plazo mayor que el doble.
   La separación relativa de potencias se justifica en la nota escrita. -/
import ParesMarcas
import CimasSinDescenso
namespace Extensiones
open Salidas TresUnos Copa SieteRelojes PlazoRama PruebaM

def horizonte (b l : Nat) := 2*b+l/4
def Afuera (l : Nat) := ∀ a c t u : Nat, t≤15*l*l → u≤15*l*l →
  let x := 3^a*2^t
  let y := 3^c*2^u
  x≠y → 9*3^(l/4)*x ≤ 2^l*((x-y)+(y-x))

theorem primera_larga {l : Nat} (hl : 0<l) :
    ∃ b, l≤2*b+l/4 ∧ b≤6*l*l+l ∧ Inicial (horizonte b l) b ∧
      l≤peso (horizonte b l) (U b) := by
  have hl2 := Nat.mul_pos (by decide : 0<6) hl
  have hl3 := Nat.mul_pos hl2 hl
  have ht : ∃ n, 6*l*l≤n ∧ n≤6*l*l+l ∧ l≤peso (2*l*(6*l)) (U n) := by
    rcases abundantes hl (6*l*l) with h|h
    · exact ⟨_,Nat.le_refl _,by omega,h⟩
    exact ⟨_,by omega,Nat.le_refl _,h⟩
  obtain ⟨n,hn,hu,hs⟩ := ht
  have hv : 2*l*(6*l)≤horizonte n l := by
    rw [show 2*l*(6*l)=2*(6*l*l) by ac_rfl]
    unfold horizonte
    omega
  have hp := Nat.le_trans hs (peso_crece hv (U n)).1
  obtain ⟨b,hb,hi,_,he,hh⟩ := hueco n (horizonte n l) (by omega)
  have hm : horizonte b l≤horizonte n l := by unfold horizonte; omega
  have hg := congrArg Prod.snd he
  simp only [marca] at hg
  have ho := (peso_crece hm (U b)).2
  have hf : l≤peso (horizonte b l) (U b) := by
    rw [show horizonte n l-horizonte b l=2*(n-b) by unfold horizonte; omega] at ho
    omega
  exact ⟨b,Nat.le_trans hf (peso_le _ _),by omega,hh _ hm,hf⟩

theorem sitio_alto {l b m u : Nat} (hu : u≤m) (hs : l≤peso m (U b)) :
    3^(2*b)*2^l ≤ mayor m u b := by
  have hx : l≤peso u (U b)+(m-u) := Nat.le_trans hs (peso_crece hu (U b)).2
  unfold mayor
  rw [Nat.pow_add,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have h := Nat.pow_le_pow_right (by decide : 0<2) hx
  rw [Nat.pow_add] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))

theorem elegir_tiempos {m l i b t u : Nat} (hl : Afuera l) (hm : m=horizonte b l)
    (hv : m≤15*l*l) (hs : l≤peso m (U b)) (ht : t≤m) (hu : u≤m)
    (he : iterar t (U i)=iterar u (U b)) : t=u ∧ marca m i=marca m b := by
  have ha := margen_marca ht i
  have hb := margen_marca hu b
  rw [he] at ha
  have hd : (mayor m u b-mayor m t i)+(mayor m t i-mayor m u b) < 9*3^m := by omega
  have hh : mayor m u b=mayor m t i := by
    apply Classical.byContradiction
    intro hn
    have hk := hl (2*b+peso u (U b)) (2*i+peso t (U i)) (m-u) (m-t)
      (by omega) (by omega) hn
    have hc := Nat.le_trans (Nat.mul_le_mul_left (9*3^(l/4)) (sitio_alto hu hs)) hk
    have hi := Nat.lt_of_le_of_lt hc (Nat.mul_lt_mul_of_pos_left hd (Nat.two_pow_pos l))
    have heq : 9*3^(l/4)*(3^(2*b)*2^l)=2^l*(9*3^m) := by
      rw [hm,horizonte,Nat.pow_add]
      ac_rfl
    exact (Nat.ne_of_lt hi) heq
  unfold mayor at hh
  have hy := NucleoPositivo.separar_potencias hh
  have hj : t=u := by omega
  subst u
  have hz := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hh
  have hp := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq hz)
  have hq := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq hz.symm)
  exact ⟨rfl,conservar ht (by simp only [marca,Prod.mk.injEq]; exact ⟨he,by omega⟩)⟩

theorem mas_del_doble {l : Nat} (hp : 0<l) (ha : Afuera l) :
    ∃ b, l≤2*b+l/4 ∧ b≤6*l*l+l ∧ Inicial (horizonte b l) b ∧
      (∀ i, 0<i → i<b → ¬ Cita (horizonte b l) (U i) (U b)) ∧
      ∀ i e f, 0<i → i<b → (e=2*i-1 ∨ e=2*i) → (f=2*b-1 ∨ f=2*b) →
        ¬ Cita (horizonte b l) (Z e) (Z f) := by
  obtain ⟨b,hb,hu,hn,hs⟩ := primera_larga hp
  have hv : horizonte b l≤15*l*l := by
    have ht := Nat.le_mul_of_pos_right l hp
    unfold horizonte
    simp only [Nat.mul_assoc] at hu ⊢
    omega
  have hf : ∀ i, 0<i → i<b → ¬ Cita (horizonte b l) (U i) (U b) := by
    rintro i hi hl ⟨t,u,ht,hx,he⟩
    exact hn i hi hl (elegir_tiempos ha rfl hv hs ht hx he).2
  refine ⟨b,hb,hu,hn,hf,?_⟩
  rintro i e f hi hl h1 h2 ⟨t,u,ht,hx,he⟩
  apply hf i hi hl
  refine ⟨t,u,ht,hx,?_⟩
  rw [←cimas_u hi h1,←cimas_u (by omega : 0<b) h2,←sumar,←sumar,
      Nat.add_comm 3 t,Nat.add_comm 3 u,sumar,sumar u 3,he]

#print axioms primera_larga
#print axioms sitio_alto
#print axioms elegir_tiempos
#print axioms mas_del_doble
end Extensiones
