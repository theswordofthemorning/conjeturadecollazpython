/- Los finales de dos primeras llegadas próximas discrepan en muchas paridades. -/
import SepararEntradas

namespace Extensiones
open Salidas TresUnos Finset PruebaM

theorem fusion_tardia (y D : ℕ) :
    ∃ L, ∀ b c t d j, 0<b → 0<d → d≤D → L≤j → j≤t →
      Visita y b t → Visita y c (t+d) →
      iterar (t-j) (U b)≠iterar (t+d-j) (U c) := by
  let M := 3*2^D
  have hm : 0<M := by unfold M; positivity
  obtain ⟨K,hK⟩ := precision_entrada y M hm
  refine ⟨K+1,?_⟩
  intro b c t d j hb hd hl hj ht hv hw he
  let u := t-j
  have ha := hK b t u hv (by unfold u; omega)
  have hg := hK c (t+d) (u+d) hw (by unfold u; omega)
  rw [show t+d-j=u+d by unfold u; omega] at he
  have hp : 0 < iterar u (U b) := by have := unidades_u hb u; omega
  let F := escala_real b u
  have hf : 0<F := by unfold F escala_real; positivity
  have hh : escala_real c (u+d)=F*2^d := by
    unfold F escala_real u
    unfold u at he
    rw [←he,Nat.pow_add]
    ac_rfl
  unfold Precisa potencia_marca at ha hg
  rw [hh] at hg
  have hx : 3*1≤M := by unfold M; have := Nat.two_pow_pos D; omega
  have hy : 3*2^d≤M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl)
  have hu : 2^d%3≠0 := by simpa using unidad_dobles (x:=1) (by decide) d
  have hr := iguales_potencias (p:=2*b+peso u (U b)) hm hf (by decide : 1%3≠0) hu hx hy
    (by simpa only [Nat.mul_one] using ha) hg
  have := Nat.lt_two_pow_self (n:=d)
  omega

def Mismos (x z m : ℕ) := ∀ r, r<m → iterar r x%2=iterar r z%2

theorem patrones {x z m : ℕ} (he : Mismos x z m) (hl : x<z) :
    peso m x=peso m z ∧ ∃ k, 0<k ∧ iterar m z=iterar m x+3^peso m x*k := by
  induction m with
  | zero => exact ⟨rfl,z-x,by omega,by simp [iterar,peso]; omega⟩
  | succ m ih =>
    obtain ⟨hp,k,hk,hv⟩ := ih (fun r hr => he r (by omega))
    have hh := he m (by omega)
    have hu : k%2=0 := by
      have : 3^peso m x%2=1 := by rw [Nat.pow_mod]; simp
      rw [hv,Nat.add_mod,Nat.mul_mod,this,Nat.one_mul] at hh
      omega
    rw [InicioTernario.peso_suma,InicioTernario.peso_suma m 1 z,
      sumar m 1 z,sumar m 1 x]
    refine ⟨by simp only [hp,peso,hh],k/2,by omega,?_⟩
    have ha : iterar m z=iterar m x+2^1*(3^peso m x*(k/2)) := by
      rw [Nat.mul_left_comm,←show k=2^1*(k/2) by omega]
      exact hv
    rw [ha,trasladar 1,Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (3^_)]

theorem precio_patron {x z m A : ℕ} (he : Mismos x z m) (hl : x≠z)
    (hx : iterar m x≤A) (hz : iterar m z≤A) :
    peso m x + peso m z ≤ 2*A := by
  have hp : ∀ a b, Mismos a b m → a<b → iterar m b≤A → peso m a+peso m b≤2*A := by
    intro a b hh hab h
    obtain ⟨ha,k,hk,heq⟩ := patrones hh hab
    have := Nat.le_mul_of_pos_right (3^peso m a) hk
    have := Nat.pow_le_pow_left (by decide : 2≤3) (peso m a)
    have := Nat.lt_two_pow_self (n:=peso m a)
    omega
  rcases Nat.lt_or_gt_of_ne hl with ho|ho
  · exact hp _ _ he ho hz
  rw [Nat.add_comm]
  exact hp _ _ (fun r hr => (he r hr).symm) ho hx

theorem partir_ultimos {t j k : ℕ} (b : ℕ) (hj : j≤k) (ht : k≤t) :
    ultimos b t k = ultimos b t j+peso (k-j) (iterar (t-k) (U b)) ∧ ultimos b t j≤j := by
  have ha := InicioTernario.peso_suma (t-k) (k-j) (U b)
  rw [show t-k+(k-j)=t-j by omega] at ha
  have hb := InicioTernario.peso_suma (t-j) j (U b)
  rw [show t-j+j=t by omega] at hb
  have := peso_le j (iterar (t-j) (U b))
  unfold ultimos
  omega

theorem discordancia_banda (y D j : ℕ) :
    ∃ k, j≤k ∧ ∀ b c t d, 0<b → 0<c → 0<d → d≤D → k≤t →
      Visita y b t → Visita y c (t+d) →
      ∃ r, j<r ∧ r≤k ∧ iterar (t-r) (U b)%2≠iterar (t+d-r) (U c)%2 := by
  obtain ⟨L,hL⟩ := fusion_tardia y D
  let J := L+j
  let A := 2^J*y
  obtain ⟨k,hk,he⟩ := impares_finales y (D+J) (2*A+2*J+1)
  refine ⟨k,by unfold J at *; omega,?_⟩
  intro b c t d hb hc hd hl ht hv hw
  by_contra hn
  have hm : Mismos (iterar (t-k) (U b)) (iterar (t+d-k) (U c)) (k-J) := by
    intro r hr
    rw [←sumar,←sumar,show t-k+r=t-(k-r) by omega,show t+d-k+r=t+d-(k-r) by omega]
    by_contra hf
    exact hn ⟨k-r,by unfold J at hr; omega,by omega,hf⟩
  have hh := hL b c t d k hb hd hl (by unfold J at hk; omega) ht hv hw
  have hx : iterar (k-J) (iterar (t-k) (U b))≤A := by
    rw [←sumar,show t-k+(k-J)=t-J by omega]
    exact tope_atras (j:=J) (by rwa [show t-J+J=t by omega])
  have hz : iterar (k-J) (iterar (t+d-k) (U c))≤A := by
    rw [←sumar,show t+d-k+(k-J)=t+d-J by omega]
    exact tope_atras (j:=J) (by rwa [show t+d-J+J=t+d by omega])
  have := precio_patron hm hh hx hz
  have := he b c t d hb hc hd (by omega) ht hv hw
  have := partir_ultimos (j:=J) b (by omega) ht
  have := partir_ultimos (j:=J) (t:=t+d) (k:=k) c (by omega) (by omega)
  omega

def distintas (b c t d k : ℕ) :=
  ((range (k+1)).filter fun r => 0<r ∧ iterar (t-r) (U b)%2≠iterar (t+d-r) (U c)%2)

theorem paridades_finales (y D n : ℕ) :
    ∃ k, ∀ b c t d, 0<b → 0<c → 0<d → d≤D → k≤t →
      Visita y b t → Visita y c (t+d) → n≤(distintas b c t d k).card := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨k,hk,hbanda⟩ := discordancia_banda y D j
    refine ⟨k,?_⟩
    intro b c t d hb hc hd hl ht hv hw
    obtain ⟨r,hr,hu,he⟩ := hbanda b c t d hb hc hd hl ht hv hw
    have hs : distintas b c t d j ⊂ distintas b c t d k := by
      constructor
      · intro a ha
        obtain ⟨ha,hh⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp ha; omega),hh⟩
      intro hf
      have hh : r ∈ distintas b c t d k := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,he⟩
      have := mem_range.mp (mem_filter.mp (hf hh)).1
      omega
    exact Nat.lt_of_le_of_lt (hj b c t d hb hc hd hl (by omega) hv hw) (card_lt_card hs)

end Extensiones

#print axioms Extensiones.fusion_tardia
#print axioms Extensiones.patrones
#print axioms Extensiones.precio_patron
#print axioms Extensiones.discordancia_banda
#print axioms Extensiones.paridades_finales
