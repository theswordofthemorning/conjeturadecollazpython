/- Cuando el final se compone de mitades, las potencias principales son rígidas. -/
import PrecisionEntrada

namespace Extensiones
open Salidas TresUnos

theorem cancelar_volumen {X Y p q F M : ℕ} (hf : 0<F)
    (ha : M*(F*X)≤(M+1)*p) (hb : M*q≤(M+1)*(F*Y)) :
    M^2*(X*q) ≤ (M+1)^2*(Y*p) := by
  apply Nat.le_of_mul_le_mul_left _ hf
  calc
    _ = M*(F*X)*(M*q) := by rw [pow_two]; ac_rfl
    _ ≤ (M+1)*p*((M+1)*(F*Y)) := Nat.mul_le_mul ha hb
    _ = _ := by rw [pow_two]; ac_rfl

theorem cerca_entera {a b M : ℕ} (hp : 0<M) (ha : 3*a≤M)
    (hh : M^2*b≤(M+1)^2*a) : b≤a := by
  by_contra hn
  have hu := Nat.mul_le_mul_left (M^2) (by omega : a+1≤b)
  have hv := Nat.mul_le_mul_left M ha
  by_cases h : a=0
  · rw [h] at hh hu
    have : 0<M^2 := by positivity
    simp at hh hu
    omega
  have hx := Nat.mul_le_mul_left a (by omega : 2≤M)
  nlinarith

theorem iguales_enteras {a b M : ℕ} (hp : 0<M) (ha : 3*a≤M)
    (hh : M^2*b≤(M+1)^2*a) (hg : M^2*a≤(M+1)^2*b) : a=b := by
  have hv := cerca_entera hp ha hh
  exact Nat.le_antisymm (cerca_entera hp (by omega) hg) hv

theorem peso_menor {X Y p q M : ℕ} (hp : 0<M) (hu : X%3≠0) (hx : 3*X≤M)
    (hh : M^2*(Y*3^p) ≤ (M+1)^2*(X*3^q))
    (hg : M^2*(X*3^q) ≤ (M+1)^2*(Y*3^p)) (hl : q≤p) : X=Y := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hl
  rw [hr,Nat.add_comm q r,Nat.pow_add,←Nat.mul_assoc Y,←Nat.mul_assoc _ (Y*3^r),←Nat.mul_assoc _ X] at hh hg
  have hq := Nat.pow_pos (n:=q) (by decide : 0<3)
  have he := iguales_enteras hp hx (Nat.le_of_mul_le_mul_right hh hq)
    (Nat.le_of_mul_le_mul_right hg hq)
  cases r with
  | zero => simpa using he
  | succ r =>
    rw [Nat.pow_succ,←Nat.mul_assoc] at he
    omega

theorem iguales_potencias {X Y p q F M : ℕ} (hp : 0<M) (hf : 0<F)
    (hu : X%3≠0) (hv : Y%3≠0) (hx : 3*X≤M) (hy : 3*Y≤M)
    (ha : M*(F*X)≤(M+1)*3^p ∧ M*3^p≤(M+1)*(F*X))
    (hb : M*(F*Y)≤(M+1)*3^q ∧ M*3^q≤(M+1)*(F*Y)) : X=Y := by
  have hl := cancelar_volumen hf ha.1 hb.2
  have hr := cancelar_volumen hf hb.1 ha.2
  rcases Nat.le_total p q with h|h
  · exact (peso_menor hp hv hy hl hr h).symm
  exact peso_menor hp hu hx hr hl h

theorem unidad_dobles {x : ℕ} (hu : x%3≠0) (d : ℕ) : 2^d*x%3≠0 := by
  induction d with
  | zero => simpa using hu
  | succ d ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega

theorem tope_atras {b y t j : ℕ} (hv : Visita y b (t+j)) :
    iterar t (U b)≤2^j*y := by
  have hh := (PodaM.intervalo j (iterar t (U b))).1
  rw [←sumar,hv.1] at hh
  exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<3))).trans hh

theorem fin_par {b u L : ℕ} (he : peso (u+L) (U b)=peso u (U b)) :
    escala_real b u=8*2^(u+L)*iterar (u+L) (U b) := by
  rw [InicioTernario.peso_suma] at he
  unfold escala_real
  rw [sumar,Nat.pow_add,←Nat.mul_assoc 8,Nat.mul_assoc _ (2^L),sin_impar (by omega)]

theorem sin_dobles {b c y j t d : ℕ} (hd : 0<d) (hl : d≤j)
    (hb : Visita y b (t+j)) (hc : Visita y c (t+d+j)) :
    iterar t (U b)≠2^d*iterar (t+d) (U c) := by
  intro hg
  have ht : iterar (t+d) (U b)=iterar (t+d) (U c) := by
    rw [sumar t d (U b),hg,Copa.dobles]
  have hq := desplazar ht (j-d)
  rw [show t+d+(j-d)=t+j by omega,hb.1] at hq
  exact hc.2 _ (by omega) hq.symm

theorem prohibir_banda {b c y j u L d M : ℕ} (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (hl : d≤j) (hp : 0<M) (hm : 3*(2^j*(2^j*y))≤M)
    (hv : Visita y b (u+L+j)) (hw : Visita y c (u+d+L+j))
    (ha : Precisa b u M) (hf : Precisa c (u+d) M)
    (he : peso (u+L) (U b)=peso u (U b)) (hg : peso (u+d+L) (U c)=peso (u+d) (U c)) :
    False := by
  have hx := tope_atras hv
  have hy := tope_atras hw
  have ht := Nat.le_mul_of_pos_left (2^j*y) (Nat.two_pow_pos j)
  have hu := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hl) hy
  have hr : 3*iterar (u+L) (U b)≤M := by omega
  have hs : 3*(2^d*iterar (u+d+L) (U c))≤M := by omega
  unfold Precisa potencia_marca at ha hf
  rw [fin_par he] at ha
  rw [fin_par hg,show 8*2^(u+d+L)*iterar (u+d+L) (U c)=
      8*2^(u+L)*(2^d*iterar (u+d+L) (U c)) by
        rw [show u+d+L=u+L+d by omega,Nat.pow_add,←Nat.mul_assoc 8,Nat.mul_assoc _ (2^d)]] at hf
  have hn := iguales_potencias hp (by positivity : 0<8*2^(u+L))
    (unidades_u hb (u+L)) (unidad_dobles (unidades_u hc (u+d+L)) d) hr hs ha hf
  rw [show u+d+L=u+L+d by omega] at hn hw
  exact sin_dobles hd hl hv hw hn

def ultimos (b t j : ℕ) := peso t (U b)-peso (t-j) (U b)

theorem alargar {b t j k : ℕ} (hl : j≤k) : ultimos b t j ≤ ultimos b t k := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : t-k≤t-j)
  unfold ultimos
  rw [hr,InicioTernario.peso_suma]
  omega

theorem ganar_en_banda (y j : ℕ) :
    ∃ k, j<k ∧ ∀ b c t d, 0<b → 0<c → 0<d → d≤j → k≤t →
      Visita y b t → Visita y c (t+d) →
      ultimos b t j + ultimos c (t+d) j < ultimos b t k + ultimos c (t+d) k := by
  let M := 3*(2^j*(2^j*y))+1
  have hm : 0<M := by unfold M; omega
  obtain ⟨N,hN⟩ := precision_entrada y M hm
  let L := N+1
  have hl : N<L := by unfold L; omega
  refine ⟨L+j,by omega,?_⟩
  intro b c t d hb hc hd hj ht hv hw
  let u := t-(L+j)
  have hu : t=u+L+j := by unfold u; omega
  have ha := hN b t u hv (by omega)
  have hf := hN c (t+d) (u+d) hw (by omega)
  have hh := prohibir_banda hb hc hd hj hm (by unfold M; omega)
    (show Visita y b (u+L+j) by rwa [←hu])
    (show Visita y c (u+d+L+j) by rwa [show u+d+L+j=t+d by omega]) ha hf
  unfold ultimos
  rw [show t-j=u+L by omega,show t+d-j=u+d+L by omega,
      show t-(L+j)=u by omega,show t+d-(L+j)=u+d by omega]
  have h1 := InicioTernario.peso_suma u L (U b)
  have h2 := InicioTernario.peso_suma (u+d) L (U c)
  have h3 := InicioTernario.peso_suma (u+L) j (U b)
  have h4 := InicioTernario.peso_suma (u+d+L) j (U c)
  rw [←hu] at h3
  rw [show u+d+L+j=t+d by omega] at h4
  by_contra hn
  apply hh <;> omega

theorem impares_finales (y D n : ℕ) :
    ∃ k, D≤k ∧ ∀ b c t d, 0<b → 0<c → 0<d → d≤D → k≤t →
      Visita y b t → Visita y c (t+d) → n≤ultimos b t k+ultimos c (t+d) k := by
  induction n with
  | zero => exact ⟨D,le_rfl,by intros; omega⟩
  | succ n ih =>
    obtain ⟨j,hj,hh⟩ := ih
    obtain ⟨k,hk,hg⟩ := ganar_en_banda y j
    refine ⟨k,by omega,?_⟩
    intro b c t d hb hc hd hl ht hv hw
    have := hh b c t d hb hc hd hl (by omega) hv hw
    have := hg b c t d hb hc hd (by omega) ht hv hw
    omega

theorem uno_abundante (y D n : ℕ) :
    ∃ k, D≤k ∧ ∀ b c t d, 0<b → 0<c → 0<d → d≤D → k≤t →
      Visita y b t → Visita y c (t+d) → n≤ultimos b t k ∨ n≤ultimos c (t+d) k := by
  obtain ⟨k,hk,he⟩ := impares_finales y D (2*n)
  refine ⟨k,hk,?_⟩
  intro b c t d hb hc hd hl ht hv hw
  have := he b c t d hb hc hd hl ht hv hw
  omega

end Extensiones

#print axioms Extensiones.iguales_potencias
#print axioms Extensiones.prohibir_banda
#print axioms Extensiones.ganar_en_banda
#print axioms Extensiones.impares_finales
#print axioms Extensiones.uno_abundante
