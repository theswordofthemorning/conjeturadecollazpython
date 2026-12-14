/- Controlar hasta la primera llegada, incluyendo los últimos sitios pequeños. -/
import BloquesPotencia
namespace VerticePotencia
open Salidas TresUnos Copa PruebaM FrecuenciaRama

def tiempos : List Nat :=
  [0,0,1,5,2,4,6,11,3,13,5,10,7,7,12,12,4,9,14,14,6,6,11,11,8,16,8,70,13,13,13,67,5]

def ultimo (x : Nat) := tiempos[x]?.getD 0

theorem bajos : ∀ x : Fin 33, 0<x.val →
    ultimo x.val≤70 ∧ iterar (ultimo x.val) x.val=1 ∧
      2^(5*ultimo x.val)≤2^(8*peso (ultimo x.val) x.val+2)*x.val^5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem cortos : ∀ x : Fin 33, ∀ h : Fin 70, 0<x.val → h.val<ultimo x.val →
    2^(5*h.val)≤2^(8*peso h.val x.val+2)*x.val^5 := by decide +kernel

theorem truncar {x : Nat} (hx : 0<x) (h : Nat) :
    ∃ m, m≤h ∧ (m=h ∨ iterar m x=1) ∧ 2^(5*m)≤2^(8*peso m x+2)*x^5 := by
  induction h generalizing x with
  | zero =>
    exact ⟨0,by omega,Or.inl rfl,Nat.le_trans (by decide : 2^(5*0)≤1)
      (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos hx))⟩
  | succ h ih =>
    by_cases hs : x<33
    · obtain ⟨hl,hu,hv⟩ := bajos ⟨x,hs⟩ hx
      change ultimo x≤70 at hl
      by_cases ht : ultimo x≤h+1
      · exact ⟨_,ht,Or.inr hu,hv⟩
      exact ⟨_,Nat.le_refl _,Or.inl rfl,cortos ⟨x,hs⟩ ⟨h+1,by omega⟩ hx
        (show h+1<ultimo x by omega)⟩
    have hp : 0<T x := by unfold T; split <;> omega
    obtain ⟨m,hm,he,hu⟩ := ih hp
    refine ⟨m+1,by omega,he.imp (fun e => by omega) (fun e => e),?_⟩
    have ht := Nat.mul_le_mul_left (2^5) hu
    rw [Nat.mul_left_comm (2^5) (2^(8*_+2)),←Nat.pow_add,show 5+5*m=5*(m+1) by omega] at ht
    have hv := Nat.le_trans ht (Nat.mul_le_mul_left _ (paso_cinco (by omega : 32<x)))
    rw [←Nat.mul_assoc,←Nat.pow_add] at hv
    rw [peso,Nat.mul_add 8,show 8*peso m (T x)+8*(x%2)+2=8*peso m (T x)+2+8*(x%2) by omega]
    exact hv

theorem llegar_pronto {x h d l : Nat} (hx : 0<x) (hd : x^5≤2^d)
    (hc : 8*peso h x+d+2≤4*h+l) (hl : l<h) : Hasta l x := by
  obtain ⟨m,hm,he,hu⟩ := truncar hx h
  have hv := Nat.le_trans hu (Nat.mul_le_mul_left _ hd)
  rw [←Nat.pow_add] at hv
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hv
  rcases he with he|he
  · subst m; omega
  have hs := InicioTernario.peso_suma m (h-m) x
  rw [Nat.add_sub_of_le hm,he,(uno _).2] at hs
  exact ⟨m,by omega,he⟩

theorem exacto_peso {x y p q w h k : Nat} (hw : 0<w)
    (ht : iterar h x≤2) (hs : 1≤p+peso h x)
    (he : iterar (h+k) (x+2^h*(3^p*w))=iterar (h+k) (y+2^h*(3^q*w))) :
    q+peso h y ≤ k+(p+peso h x) := by
  rw [sumar,sumar h k (y+_),trasladar,trasladar,
      ←Nat.mul_assoc (3^(peso h x)),←Nat.mul_assoc (3^(peso h y)),
      ←Nat.pow_add,←Nat.pow_add,Nat.add_comm (peso h x),Nat.add_comm (peso h y)] at he
  have hl := (envolvente (Nat.le_refl k) (iterar h y+3^(q+peso h y)*w)).1
  rw [←he] at hl
  have hu := Nat.le_trans hl
    (envolvente (Nat.le_refl k) (iterar h x+3^(p+peso h x)*w)).2
  have hv : 3≤3^(p+peso h x)*w := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) hs)
    (Nat.le_mul_of_pos_right _ hw)
  have ht' : iterar h x+3^(p+peso h x)*w+1<3^(p+peso h x+1)*w := by
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega
  have hh := Nat.lt_of_le_of_lt hu (Nat.mul_lt_mul_of_pos_left ht' (Nat.pow_pos (by decide)))
  rw [←Nat.mul_assoc,←Nat.pow_add] at hh
  have hh' : 3^(q+peso h y)*w<3^(k+(p+peso h x+1))*w := by omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp (Nat.lt_of_mul_lt_mul_right hh')
  omega

#print axioms bajos
#print axioms cortos
#print axioms truncar
#print axioms llegar_pronto
#print axioms exacto_peso
end VerticePotencia
