import Tercera

/-!
  Al llegar a un empate las etiquetas pueden permutarse. La cantidad
  balance y las hipótesis sobre los tres desplazamientos se conservan.
  En los dos hijos queda un par a distancia a lo sumo uno.
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Couple
variable {x : ℝ} {p q r : Pt} {n : ℕ}

theorem ordena {P : Pt → Pt → Pt → Prop}
    (g : ∀ {a b c}, P a b c → P b c a) (s : ∀ {a b c}, P a b c → P b a c)
    (h : P p q r) (n : ℕ) (x : ℝ) :
    ∃ a b c : Pt, a.1 ≤ b.1 ∧ b.1 ≤ c.1 ∧ P a b c ∧
      balance n x p q r = balance n x a b c := by
  by_cases e : p.1≤q.1 ∧ q.1≤r.1
  · exact ⟨p,q,r,e.1,e.2,h,rfl⟩
  by_cases f : q.1≤r.1 ∧ r.1≤p.1
  · exact ⟨q,r,p,f.1,f.2,g h,giro ..⟩
  by_cases i : r.1≤p.1 ∧ p.1≤q.1
  · exact ⟨r,p,q,i.1,i.2,g (g h),(giro ..).symm⟩
  by_cases j : q.1≤p.1 ∧ p.1≤r.1
  · exact ⟨q,p,r,j.1,j.2,s h,cambio12 ..⟩
  by_cases k : p.1≤r.1 ∧ r.1≤q.1
  · exact ⟨p,r,q,k.1,k.2,g (s h),(cambio12 ..).trans (giro ..)⟩
  exact ⟨r,q,p,by omega,by omega,g (g (s h)),(cambio12 ..).trans (giro ..).symm⟩

def correctas (x : ℝ) (p q r : Pt) : Prop :=
  0 ≤ v x p ∧ 0 ≤ v x q ∧ 0 ≤ v x r

def limites (l u : ℕ) (p : Pt) : Prop := l ≤ p.1 ∧ p.1 ≤ u

def empate_hijo (x : ℝ) (l u : ℕ) (p q r : Pt) : Prop :=
  correctas x p q r ∧ limites l u p ∧ limites l u q ∧ limites l u r ∧
    (gap p q ≤ 1 ∨ gap q r ≤ 1 ∨ gap r p ≤ 1)

def Cotado (n : ℕ) := ∀ {p q r : Pt} {x : ℝ}, p.1 ≤ q.1 → q.1 ≤ r.1 →
  correctas x p q r → balance n x p q r ≤ (area p q r:ℝ)

theorem gira_hijo {l u : ℕ} (h : empate_hijo x l u p q r) :
    empate_hijo x l u q r p := by
  unfold empate_hijo correctas at *
  tauto

theorem cambia_hijo {l u : ℕ} (h : empate_hijo x l u p q r) :
    empate_hijo x l u q p r := by
  unfold empate_hijo correctas at *
  rw [gap_swap q p,gap_swap p r,gap_swap r q]
  tauto

theorem empate_sigue (h : p.1≤q.1) (i : q.1≤r.1)
    (he : p.1=q.1 ∨ q.1=r.1) (hv : correctas x p q r) (b : ℕ) :
    empate_hijo (root x b) p.1 (r.1+1) (adv b p) (adv b q) (adv b r) := by
  refine ⟨⟨adv_nn hv.1 _,adv_nn hv.2.1 _,adv_nn hv.2.2 _⟩,?_⟩
  simp only [limites,gap,Nat.dist,adv_level]
  omega

theorem hijo (ih : Cotado n) (h : p.1≤q.1) (i : q.1≤r.1)
    (he : p.1=q.1 ∨ q.1=r.1) (hv : correctas x p q r) (b : ℕ) :
    balance n (root x b) (adv b p) (adv b q) (adv b r) ≤
      (area p q r:ℝ)+6100*((gap p r:ℝ)+1) := by
  have a := empate_sigue h i he hv b
  obtain ⟨u,v,w,hu,hv',⟨hc,u1,v1,w1,d⟩,e⟩ :=
    ordena (P:=empate_hijo (root x b) p.1 (r.1+1)) (fun h => gira_hijo h)
      (fun h => cambia_hijo h) a n (root x b)
  rw [e]
  refine (ih hu hv' hc).trans ?_
  have hs : gap u w ≤ gap p r+1 := by
    unfold limites at u1 w1
    unfold gap Nat.dist
    omega
  have hl : gap u v ≤ 1 ∨ gap v w ≤ 1 := by
    rw [gap_swap w u,adicion hu hv'] at d
    omega
  exact_mod_cast salto h i he hu hv' hs hl

#print axioms ordena
#print axioms empate_sigue
#print axioms hijo
end TresPistas
