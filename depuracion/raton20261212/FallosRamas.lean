/- Las obstrucciones a los siete candidatos llenarían escalas en las tres partes. -/
import TablaImpulso

namespace Ramas
open Salidas Copa TresUnos Banda SaltoTrece SieteRelojes

def Obstaculo (c m : Nat) := m%4=3 ∧ Parte c m ∧ ¬Une m (2*m)

theorem semilla {c n : Nat} (hc : c≤2) (hn : 0<n) (hf : ¬ Llega n) :
    ∃ m, Obstaculo c m := by
  apply Classical.byContradiction
  intro hh
  apply hf
  apply concluir (camino hc) _ n hn
  intro a ha hp
  obtain ⟨k,v,he,hv⟩ := descomponer a ha
  rw [he] at hp ⊢
  have hm : (3^k*v)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,hv]; simp
  have h1 : Une (3^k*v) (2*(3^k*v)) := by
    by_cases hr : (3^k*v)%4=3
    · exact Classical.byContradiction (fun h => hh ⟨_,hr,transportar hc k v hp,h⟩)
    exact comun _ hm (fun h => False.elim (hr h))
  have h2 := mover k (2*v) (by omega)
  rw [Nat.mul_left_comm (2^k), Nat.mul_left_comm (3^k)] at h2
  exact (mover k v (by omega)).encadena (h1.encadena h2.inv)

theorem propagar {c m : Nat} (hc : c≤2) (h : Obstaculo c m) :
    ∃ a, m<a ∧ a≤576*m ∧ Obstaculo c a := by
  obtain ⟨hr,hp,hf⟩ := h
  apply Classical.byContradiction
  intro ht
  have he : Entre c m := by
    intro a hl hu ha hb
    by_cases h3 : a%4=3
    · exact Classical.byContradiction (fun hh => ht ⟨a,hl,hu,h3,hb,hh⟩)
    exact comun _ ha (fun h => False.elim (h3 h))
  apply hf
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl
  · exact avance_0 m hr hp he
  · exact avance_1 m hr hp he
  · exact avance_2 m hr hp he

theorem escala {c n : Nat} (hc : c≤2) (hn : 0<n) (hf : ¬ Llega n) :
    ∃ A, 0<A ∧ ∀ Y, A≤Y → ∃ m, Y≤m ∧ m≤576*Y ∧ Obstaculo c m := by
  obtain ⟨a,ha⟩ := semilla hc hn hf
  refine ⟨a,by unfold Obstaculo at ha; omega,?_⟩
  suffices aux : ∀ k, ∃ m, a+k≤m ∧ m≤576*(a+k) ∧ Obstaculo c m by
    intro Y hy
    simpa [Nat.add_sub_of_le hy] using aux (Y-a)
  intro k
  induction k with
  | zero => exact ⟨a,by omega,by omega,ha⟩
  | succ k ih =>
    obtain ⟨m,hl,hu,hm⟩ := ih
    by_cases hh : a+k<m
    · exact ⟨m,by omega,by omega,hm⟩
    obtain ⟨w,hw,ht,he⟩ := propagar hc hm
    exact ⟨w,by omega,by omega,he⟩

#print axioms propagar
#print axioms escala

theorem primer_salto {m x : Nat} (hr : m%4=3) (he : 4*x+1=3*m) :
    Une m (2*m) ↔ Junta x (9*x+2) := by
  have h1 : Junta (2*m-1) (4*x) := by
    refine ⟨1,0,?_⟩
    simp only [iterar]
    exact paso _ (by omega)
  have h2 : Junta (2*(2*m)-1) (9*m-1) := by
    refine ⟨2,0,?_⟩
    simp only [iterar]
    rw [paso (x:=2*(2*m)-1) (6*m-1) (by omega),paso (9*m-1) (by omega)]
  have h3 := pareja (9*m) (by omega)
  rw [show 3*(9*m)-1=4*(9*x+2) by omega] at h3
  have ha := trans h1 (cuatro x)
  have hb := trans h2 (trans h3 (cuatro _))
  exact ⟨fun h => trans (vuelta ha) (trans h hb),
         fun h => trans ha (trans h (vuelta hb))⟩

theorem otro {c x : Nat} (hc : c≤2) (hx : Saltos c x) (hf : ¬Junta x (9*x+2)) :
    ∃ y, x<y ∧ 4*y+1≤576*(4*x+1) ∧ Saltos c y ∧ ¬Junta y (9*y+2) := by
  let m := (4*x+1)/3
  have hm : m%4=3 ∧ 4*x+1=3*m ∧ Parte c m := by
    unfold Saltos at hx
    unfold m Parte
    omega
  have ht : Obstaculo c m := ⟨hm.1,hm.2.2,fun h => hf ((primer_salto hm.1 hm.2.1).mp h)⟩
  obtain ⟨a,hl,hu,ha,hp,he⟩ := propagar hc ht
  have hs := resto hc ha hp 0
  simp only [Nat.pow_zero,Nat.one_mul] at hs
  exact ⟨(3*a)/4,by omega,by omega,hs,
    fun h => he ((primer_salto ha (by omega)).mpr h)⟩

theorem los_siete {c m : Nat} (hc : c≤2) (h : Obstaculo c m) :
    ∃ i, i<2^74 ∧ Saltos c (9^i*(3*m)/4) ∧ ¬Acierto (9^i*(3*m)/4) := by
  obtain ⟨hm,hp,hf⟩ := h
  apply Classical.byContradiction
  intro hh
  apply hf
  apply comun _ (by omega)
  intro _ i hi
  exact Classical.byContradiction (fun he => hh ⟨i,hi,resto hc hm hp i,he⟩)

theorem siguiente_fallo (B : Nat) (hb : ∀ i, i<2^74 → 9^i≤B)
    {c x : Nat} (hc : c≤2) (hx : Saltos c x) (hf : ¬Acierto x) :
    ∃ y, x<y ∧ 4*y+1≤576*B*(4*x+1) ∧ Saltos c y ∧ ¬Acierto y := by
  have hg : ¬Junta x (9*x+2) := by
    intro he
    have ht := SieteRelojes.escala x 1
    exact hf ⟨1,by decide,by decide,by rwa [show destino x 1=9*x+2 by omega]⟩
  obtain ⟨z,hz,hl,hs,hn⟩ := otro hc hx hg
  let a := (4*z+1)/3
  have ha : a%4=3 ∧ 4*z+1=3*a ∧ Parte c a := by
    unfold Saltos at hs
    unfold a Parte
    omega
  have ht : Obstaculo c a := ⟨ha.1,ha.2.2,fun h => hn ((primer_salto ha.1 ha.2.1).mp h)⟩
  obtain ⟨i,hi,hp,he⟩ := los_siete hc ht
  have hf' := lugar a i ha.1
  have hh := Nat.mul_le_mul (hb i hi) (show 3*a≤576*(4*x+1) by omega)
  rw [Nat.mul_left_comm B 576,← Nat.mul_assoc 576] at hh
  exact ⟨_,by omega,by omega,hp,he⟩

#print axioms otro
#print axioms siguiente_fallo
end Ramas
