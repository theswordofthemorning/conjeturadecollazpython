import PresupuestoBajo

/-!
  Las dos clases de hojas van en lotes separados para conservar
  sus diferentes anchuras. La separación por paridad funciona
  en cada lote.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}
variable {θ : Prop} {l : BWord} {P : ℝ}
open Real
local notation "tr" => (2^1200:ℕ)
local notation "tope" => (414854:ℕ)
local notation "bits" => (17056:ℕ)
variable {f : Ficha} {I J : Finset Ficha}

theorem Doble.unir (hr : r<tope) (hm : 0<m) (hq : 1/220 ≤ q) (hq' : q<1)
    (ha : Rama x (4*x) 0 2) (hb : Rama x y 1 k)
    (hs : Doble u B (4*x) r (e+2) (m*q))
    (ht : Doble u B y (r+1) (e+k) (m*(1-q))) : Doble u B x r e m := by
  obtain ⟨S,U,hl,hl',ha',hs⟩ := hs
  obtain ⟨S',U',hv,hv',hb',ht⟩ := ht
  obtain ⟨h,hd⟩ := hl.junta hv ha hb
  obtain ⟨h',hd'⟩ := hl'.junta hv' ha hb
  refine ⟨_,_,h,h',fun f hf => (mem_union.mp hf).elim (ha' f) (hb' f),?_⟩
  have h0 := budget_split (X:=2^bits) (j:=tope-(r+1)) (by positivity) hm hq hq'
  rw [show tope-(r+1)+1=tope-r by omega] at h0
  rw [card_union_of_disjoint hd,card_union_of_disjoint hd',
    Nat.cast_add,Nat.cast_add,add_mul,add_mul,add_add_add_comm]
  exact h0.trans (add_le_add hs ht)

theorem Doble.antes (ha : Rama x (4*x) 0 2)
    (hs : Doble u B (4*x) r (e+2) m) : Doble u B x r e m := by
  obtain ⟨S,U,hl,hl',ha',hs⟩ := hs
  exact ⟨_,_,hl.antes ha,hl'.antes ha,ha',hs⟩

theorem cortar (hv : Etiquetas v) (pp : Plan tope bits H 19000)
    (hh : Espacio u B) (h : Nodo u tope H x r e v m A)
    (p : Salvo r e A) (ht : Protegido B x r)
    (hn : 2*tope+19000 ≤ n+e) : Doble u B x r e m := by
  induction n using Nat.strong_induction_on generalizing x r e m A with
  | h n ih =>
    by_cases hs : tope-r=0 ∨ (2:ℝ)^bits*m≤1
    · exact bueno_final pp h p hh ht hs
    push Not at hs
    have hx := h.tramo.digito
    have hd : r<tope := by omega
    have avanzar {z k j : ℕ} {w : ℝ} (hr : Rama x z j k) (hz : z%3=2) (hj : r+j≤tope)
        (hj' : j≤1) (hc : Carga v z w (avanza j k A)) :
        Doble u B z (r+j) (e+k) w := by
      have hijo := h.sigue pp hv hs.2.le hj hr hz hc
      by_cases hb : Baja (r+j) (e+k)
      · exact bajo_final hijo hb (vuelve p hb)
      have he := hr.paso
      have hi := (hijo.final pp).tiempo
      have hg : Protegido B z j := cubierto hr.camino ((Nat.mul_le_mul_right B
        (Nat.pow_le_pow_right (by decide : 0<2) hj')).trans_lt (altura_actual h p hh))
      exact ih (n-k) (by omega) hijo (sigue_alta p hb) (ht.une hr.camino hg) (by omega)
    have he := eje (show 0<x by omega)
    have hx4 : 4*x%3=2 := by omega
    rcases divide hv.1 hx h.masa with hc|⟨y,k,q,hy,hr,hq,hq',hc,hs'⟩
    · exact (avanzar he hx4 h.cupo (by decide) hc).antes he
    exact Doble.unir hd h.masa.vivo hq hq' he hr (avanzar he hx4 h.cupo (by decide) hc)
      (avanzar hr hy hd le_rfl hs')

theorem inicio_doble (hv : Etiquetas v) (hu : u%3=2) (hh : Espacio u B) :
    Doble u B u 0 0 1 := by
  have hp : Plan tope bits 18950 19000 := ⟨by decide,by decide +kernel⟩
  have hi : (1:ℝ) ≤ raw v u := by exact_mod_cast hv.2.1 _ hu
  refine cortar hv hp hh (e:=0) (A:=1) (n:=2*tope+19000) ?_ ?_ ?_ le_rfl
  · refine ⟨raiz hu,⟨one_pos,le_rfl,le_rfl,?_⟩,?_,Nat.zero_le _⟩
    · rw [one_pow,one_pow,one_mul]
      exact one_le_pow₀ hi
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  · rw [Salvo,pow_zero,pow_zero,one_mul,one_mul]
    exact_mod_cast (show 1≤(2:ℕ)^1200 from Nat.two_pow_pos 1200)
  · exact fun _ h => (Nat.not_lt_zero _ h).elim

#print axioms Doble.unir
#print axioms cortar
#print axioms inicio_doble

end
end Ratón.Tronco
