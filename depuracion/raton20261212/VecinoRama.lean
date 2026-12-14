/- Una coincidencia cercana de un solo vecino controla el desfase en el centro. -/
import PeriodoNucleo
import PrefijoOnce

namespace FrecuenciaRama
open Salidas TresUnos Copa PlazoRama

def vecino (h x c w : Nat) := iterar h (x+2^h*(c*w))
def pruebaVecino (x y c d : Nat) := ∀ b, ∃ h w, b≤h ∧ 0<w ∧
    Cita (h/10) (vecino h x c w) (vecino h y d w)
def uniforme (x y c d : Nat) :=
  ∃ L H, ∀ h, H≤h → Dirigir.Extension L h x y c d

theorem techo (h x : Nat) : iterar h x+1≤3^(peso h x)*(x+1) := by
  induction h generalizing x with
  | zero => simp [iterar,peso]
  | succ h ih =>
    rw [iterar,peso,Nat.pow_add,Nat.mul_assoc]
    apply Nat.le_trans (ih (T x))
    apply Nat.mul_le_mul_left
    unfold T
    split
    · rename_i he; rw [he]; omega
    · rename_i he; rw [show x%2=1 by omega]; omega

def coste (x c : Nat) := (x+1+c).log2+1

theorem banda_vecino {c w : Nat} (hc : 0<c) (hw : 0<w) (x h : Nat) :
    3^(peso h x)*w ≤ vecino h x c w+1 ∧
    vecino h x c w+1 ≤ 3^(peso h x+coste x c)*w := by
  unfold vecino
  rw [trasladar,Nat.pow_add,Nat.mul_assoc]
  have he := Nat.mul_le_mul_left (3^(peso h x)) (Nat.le_mul_of_pos_left w hc)
  refine ⟨by omega,?_⟩
  have hp : x+1+c≤3^(coste x c) :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n:=x+1+c)))
      (Nat.pow_le_pow_left (by decide) _)
  have hs := Nat.mul_le_mul_right w hp
  rw [Nat.add_mul] at hs
  have hu := Nat.le_mul_of_pos_right (x+1) hw
  have hv := Nat.mul_le_mul_left (3^(peso h x))
    (show x+1+c*w≤3^(coste x c)*w by omega)
  rw [Nat.mul_add] at hv
  have := techo h x
  omega

theorem desigualdad {x y c d w h l : Nat} (hc : 0<c) (hd : 0<d) (hw : 0<w)
    (he : Cita l (vecino h x c w) (vecino h y d w)) :
    peso h y≤l+(peso h x+coste x c) := by
  obtain ⟨i,j,hi,hj,he⟩ := he
  have hl := (PruebaM.envolvente hj (vecino h y d w)).1
  rw [←he] at hl
  have h1 := Nat.le_trans hl (PruebaM.envolvente hi (vecino h x c w)).2
  have h2 := Nat.le_trans (banda_vecino hd hw y h).1 h1
  have h3 := Nat.le_trans h2 (Nat.mul_le_mul_left (3^l) (banda_vecino hc hw x h).2)
  rw [←Nat.mul_assoc,← Nat.pow_add] at h3
  exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_mul_le_mul_right h3 hw)

theorem compara {x y c d : Nat} (hc : 0<c) (hd : 0<d) (hv : pruebaVecino x y c d) :
    Ambos x y := by
  intro b
  obtain ⟨h,w,hh,hw,he⟩ := hv (b+90*(coste x c+coste y d))
  have hs : Cita (h/10) (vecino h y d w) (vecino h x c w) := by
    obtain ⟨i,j,hi,hj,he⟩ := he
    exact ⟨j,i,hj,hi,he.symm⟩
  have := desigualdad hc hd hw he
  have := desigualdad hd hc hw hs
  exact ⟨h,by omega,by omega⟩

theorem ejemplar {x y c d : Nat} (hu : uniforme x y c d) : pruebaVecino x y c d := by
  obtain ⟨L,H,hu⟩ := hu
  intro b
  let h := H+b+10*L
  obtain ⟨l,w,hl,_,he⟩ := hu h (by unfold h; omega)
  have hh := he 1
  rw [sumar,sumar h l (y+_)] at hh
  have ht : l≤h/10 := by unfold h; omega
  exact ⟨h,w+2^l*1,by unfold h; omega,by have := Nat.pow_pos (by decide : 0<2) (n:=l); omega,
    l,l,ht,ht,hh⟩

#print axioms desigualdad
#print axioms compara
#print axioms ejemplar

theorem final_chico {x : Nat} (hx : Llega x) : ∃ H, ∀ h, H≤h → iterar h x≤2 := by
  obtain ⟨k,hk⟩ := hx
  refine ⟨k,?_⟩
  intro h hh
  rw [show h=k+(h-k) by omega,sumar,hk,(PruebaM.uno _).1]
  omega

theorem junta_chicos {h x y s p G : Nat}
    (hx : iterar h x≤2) (hy : iterar h y≤2)
    (hs : s+peso h x≤p+peso h y) (hg : p+peso h y≤s+peso h x+G) :
    Dirigir.Extension (16*G+16) h x y (3^s) (3^p) := by
  let g := p+peso h y-(s+peso h x)
  have hj : p+peso h y=g+(s+peso h x) := by unfold g; omega
  have ho : 3^(s+peso h x)%2=1 := by rw [Nat.pow_mod]; simp
  have ht : Dirigir.Cerca (2^(2*g+2)) (3^g) (iterar h x) (iterar h y) := by
    have hv := Nat.pow_le_pow_left (by decide : 3≤2^2) g
    rw [←Nat.pow_mul] at hv
    have := Nat.mul_le_mul_left (3^g) hx
    have := Nat.pow_pos (by decide : 0<3) (n:=g)
    unfold Dirigir.Cerca
    rw [Nat.pow_add]
    omega
  obtain ⟨l,w,hl,hw,he⟩ := Dirigir.dirigir _ _ _ _ _ ho ht
  refine ⟨l,w,by unfold g at *; omega,hw,?_⟩
  intro z
  rw [sumar,sumar h l (y+_),trasladar,trasladar,
      ←Nat.mul_assoc (3^(peso h x)),←Nat.mul_assoc (3^(peso h y)),
      ←Nat.pow_add,←Nat.pow_add,Nat.add_comm (peso h x),Nat.add_comm (peso h y),
      hj,Nat.pow_add 3 g]
  exact he z

theorem continuaciones {x y : Nat} (hx : Llega x) (hy : Llega y) (s p : Nat) :
    uniforme x y (3^s) (3^p) := by
  obtain ⟨a,ha⟩ := final_chico hx
  obtain ⟨b,hb⟩ := final_chico hy
  obtain ⟨c,hc⟩ := cerca hx
  obtain ⟨d,hd⟩ := cerca hy
  refine ⟨16*(s+p+c+d)+16,a+b,?_⟩
  intro h hh
  have ht := ha h (by omega)
  have hu := hb h (by omega)
  have := hc h
  have := hd h
  rcases Nat.le_total (s+peso h x) (p+peso h y) with h1|h1
  · exact junta_chicos ht hu h1 (by omega)
  exact Dirigir.invertir (junta_chicos hu ht h1 (by omega))

theorem vecino729 {p : Nat} (hp : 1≤p) : CotaRama.Ley ↔
    ∀ k, Resta729 p k → pruebaVecino (base p k) (729*base p k) 1 729 := by
  constructor
  · intro h k _
    exact ejemplar (continuaciones (h (base p k) (by unfold base; omega))
      (h (729*base p k) (by unfold base; omega)) 0 6)
  intro h
  exact (frecuencia hp).mpr (fun k hk => compara (by decide : 0<1) (by decide : 0<729) (h k hk))

theorem uniforme729 {p : Nat} (hp : 1≤p) : CotaRama.Ley ↔
    ∀ k, Resta729 p k → uniforme (base p k) (729*base p k) 1 729 := by
  constructor
  · intro h k _
    exact continuaciones (h (base p k) (by unfold base; omega))
      (h (729*base p k) (by unfold base; omega)) 0 6
  intro h
  exact (vecino729 hp).mpr (fun k hk => ejemplar (h k hk))

#print axioms continuaciones
#print axioms vecino729
#print axioms uniforme729
end FrecuenciaRama
