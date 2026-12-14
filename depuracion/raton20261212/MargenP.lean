/- Al entrar en el ciclo 1,2 el margen de los relojes queda acotado. -/
import VecindadP
namespace PositivasP
open Salidas Copa SieteRelojes TresUnos

theorem uniforme {x : Nat} (hx : Llega x) :
    ∃ k, ∀ i, iterar i x<2^k := by
  obtain ⟨n,he⟩ := hx
  let k := maximo n x + 2
  have hl := Nat.lt_two_pow_self (n:=k)
  exact ⟨k,limite (Or.inl he) (by unfold k at *; omega) (by unfold k at *; omega)⟩

theorem todos_acotados (x D : Nat) (hx : ∀ d, d≤D → Llega (destino x d)) :
    ∃ k, ∀ d, d≤D → ∀ i, iterar i (destino x d)<2^k := by
  induction D with
  | zero =>
    obtain ⟨k,hk⟩ := uniforme (hx 0 (by decide))
    exact ⟨k,fun d hd => by rw [show d=0 by omega]; exact hk⟩
  | succ D ih =>
    obtain ⟨k,hk⟩ := ih (fun d hd => hx d (by omega))
    obtain ⟨l,hl⟩ := uniforme (hx (D+1) (Nat.le_refl _))
    refine ⟨k+l,?_⟩
    intro d hd i
    by_cases hh : d≤D
    · exact Nat.lt_of_lt_of_le (hk d hh i) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show d=D+1 by omega]
    exact Nat.lt_of_lt_of_le (hl i) (Nat.pow_le_pow_right (by decide) (by omega))

theorem necesario {x : Nat} (hx : ∀ d, d≤7 → Llega (destino x d))
    (hn : ¬∃ h, Equilibrio x h) :
    ∃ k, ∀ m v h, 0<v → h+k≤m → ¬Encuentro (x+2^m*v) h := by
  obtain ⟨k,hk⟩ := todos_acotados x 7 hx
  refine ⟨k,?_⟩
  rintro m v h hv hm ⟨d,i,j,hd,hu,hi,hj,he⟩
  have ht : 2^k≤2^(m-h)*v := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.le_mul_of_pos_right _ hv)
  have ha := hk 0 (by decide) i
  rw [Dirigir.destino_cero] at ha
  have hb := hk d hu j
  rw [show 2^m*v=2^h*(2^(m-h)*v) by rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (by omega)]] at he
  exact hn ⟨h,d,i,hd,hu,hi,(recuperar hi hj (Nat.lt_of_lt_of_le ha ht)
    (Nat.lt_of_lt_of_le hb ht) he).2⟩

theorem fase {x n h : Nat} (hx : iterar n x=1) (hh : n≤h) :
    iterar h x≤2 ∧ peso h x = peso n x + (h-n+1)/2 := by
  have he := PruebaM.uno (h-n)
  have ha := sumar n (h-n) x
  have hp := InicioTernario.peso_suma n (h-n) x
  rw [Nat.add_sub_of_le hh,hx,he.1] at ha
  rw [Nat.add_sub_of_le hh,hx,he.2] at hp
  omega

theorem cerrar_orden {a b p q G C : Nat} (ha : a≤2) (hb : b≤2)
    (hp : p≤q) (hg : q≤p+G) (hc : C%2=1) :
    ∃ t r, 0<t ∧ r≤16*G+16 ∧
      iterar r (a+3^p*C*t)=iterar r (b+3^q*C*t) := by
  let g := q-p
  have h0 : (3^p*C)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,hc]; simp
  have ht : Dirigir.Cerca (2^(2*g+2)) (3^g) a b := by
    have hl := Nat.pow_le_pow_left (by decide : 3≤2^2) g
    have hu := Nat.mul_le_mul_left (3^g) ha
    have hh : 0<3^g := Nat.pow_pos (by decide)
    unfold Dirigir.Cerca
    rw [Nat.pow_add,Nat.pow_mul]
    omega
  obtain ⟨r,w,hr,_,he⟩ := Dirigir.dirigir _ _ _ _ _ h0 ht
  refine ⟨w+2^r*1,r,by have := Nat.two_pow_pos r; omega,by unfold g at *; omega,?_⟩
  have hh := he 1
  rw [←Nat.mul_assoc (3^g) (3^p),←Nat.pow_add,show g+p=q by unfold g; omega] at hh
  exact hh

#print axioms necesario
#print axioms cerrar_orden

theorem cerrar_pesos {a b p q G C : Nat} (ha : a≤2) (hb : b≤2)
    (hl : p≤q+G) (hg : q≤p+G) (hc : C%2=1) :
    ∃ t r, 0<t ∧ r≤16*G+16 ∧
      iterar r (a+3^p*C*t)=iterar r (b+3^q*C*t) := by
  by_cases hp : p≤q
  · exact cerrar_orden ha hb hp hg hc
  obtain ⟨t,r,ht,hr,he⟩ := cerrar_orden hb ha (by omega : q≤p) hl hc
  exact ⟨t,r,ht,hr,he.symm⟩

theorem suficiente {x : Nat} (hx : Llega x) (hy : Llega (destino x 1)) :
    ∃ k, ∀ m C, k≤m → C%2=1 → ∃ t, 0<t ∧ Encuentro (x+2^m*(C*t)) (m+k) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  let G := u+v+3
  refine ⟨16*G+16,?_⟩
  intro m C hm hc
  obtain ⟨ha,hp⟩ := fase hu (by unfold G at hm; omega : u≤m)
  obtain ⟨hb,hq⟩ := fase hv (by unfold G at hm; omega : v≤m)
  have h1 := PruebaM.peso_le u x
  have h2 := PruebaM.peso_le v (destino x 1)
  obtain ⟨t,r,ht,hr,he⟩ := cerrar_pesos (p:=peso m x) (q:=peso m (destino x 1)+2) (G:=G)
    ha hb (by unfold G; omega) (by unfold G; omega) hc
  refine ⟨t,ht,1,m+r,m+r,by decide,by decide,Nat.add_le_add_left hr m,Nat.add_le_add_left hr m,?_⟩
  rw [sumar,sumar m r (destino _ _),Dirigir.desplazar,Nat.mul_left_comm (9^1) (2^m),
    trasladar,trasladar]
  rw [Nat.pow_add] at he
  simp only [Nat.mul_assoc] at he
  exact he

theorem margen {x : Nat} (hx : ∀ d, d≤7 → Llega (destino x d))
    (hn : ¬∃ h, Equilibrio x h) :
    ∃ k, ∀ m C, k≤m → C%2=1 →
      (∀ t, 0<t → ¬Encuentro (x+2^m*(C*t)) (m-k)) ∧
      (∃ t, 0<t ∧ Encuentro (x+2^m*(C*t)) (m+k)) := by
  have hx' := hx 0 (by decide)
  rw [Dirigir.destino_cero] at hx'
  obtain ⟨u,hu⟩ := necesario hx hn
  obtain ⟨v,hv⟩ := suficiente hx' (hx 1 (by decide))
  refine ⟨u+v,?_⟩
  intro m C hm hc
  constructor
  · intro t ht
    exact hu _ _ _ (Nat.mul_pos (by omega : 0<C) ht) (by omega)
  obtain ⟨t,ht,d,i,j,hd,he,hi,hj,hg⟩ := hv m C (by omega) hc
  exact ⟨t,ht,d,i,j,hd,he,by omega,by omega,hg⟩

#print axioms suficiente
#print axioms margen
end PositivasP
