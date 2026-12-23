import CodexBVueltasAfines

/- Codex B · Una misma progresión para el recorrido completo.
   La cubierta de excepciones ya usada para las vueltas también sirve aquí. -/
namespace CodexBMayorParte
open Salidas Finset CodexBFila CodexBPrimerExceso CodexBArbolCima
open CodexBDespuesCima CodexBCertificadoLocal CodexBProgresionCopia CodexBVueltasAfines
variable {x y b i K H J D k : ℕ} {S : Finset ℕ}

theorem despues_de_cima (p : Admite x) (t : Tope x K b i)
    (a : 3^(H+H)<b+1) (h : 0<H) (r : Corto b H)
    (w : ∀ z, Zona b z → iterar K x<z) : Modelo K H x := by
  obtain ⟨j,f,g⟩ := hasta (entrada t)
  have u : j≤i := by
    by_contra! d
    have := g _ d
    have := t.2.1
    omega
  have m := u.trans t.1
  refine ⟨p,h,b,j,m,a,r,⟨f,g⟩,?_,?_⟩
  · intro n v
    rw [←f,←sumar,f]
    exact t.2.2 (j+n) (by omega)
  intro z e
  rw [←f,←sumar,Nat.add_sub_of_le m]
  exact w z e

theorem grande (t : 312*J≤D) (w : 2^D≤x) (l : x≤b) :
    3^(78*J+78*J)<b+1 := by
  have a := Nat.pow_le_pow_left (by decide : (3:ℕ)≤2^2) (78*J+78*J)
  rw [←pow_mul] at a
  exact a.trans_lt (lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (by omega : 2*(78*J+78*J)≤D)) (by omega))

theorem tipico (p : Admite x) (e : Escala D x) (h : 0<J) (d : 312*J≤D)
    (w : x∉CodexBVecindad.fuera D J) : Modelo (52*J) (78*J) x := by
  unfold CodexBVecindad.fuera at w
  rw [mem_union,mem_union] at w
  push Not at w
  obtain ⟨b,i,l,g⟩ := maximo p (show 0<52*J by omega)
  have r := temprano e g l w.1.1
  have f : b+1<2^J*x := by
    have u := CodexBReservaCaja.cota x i
    rw [g.2.1] at u
    exact u.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right
      (by decide) r) (show 0<x by have := p.1;omega))
  have k : b+1<2^(J+1+D) := by
    rw [add_assoc,pow_add _ J]
    exact f.trans (Nat.mul_lt_mul_of_pos_left e.2 (by positivity))
  have neg : b+1∉CodexBVecindad.largo D J ∪ CodexBVecindad.rapido D J := by
    intro m
    exact w.2 (CodexBVecindad.anterior (g.2.1 ▸ m : iterar i x ∈ _) r)
  rw [mem_union] at neg
  have c := corta_salida (by have := e.1;omega : 2^D≤b+1) k (fun s=>neg (.inl s))
  refine despues_de_cima p g (grande d e.1 l) (by omega) c ?_
  intro z q
  have u := bajo e (by omega) w.1.2
  obtain ⟨j,v,t⟩ := fecha (by omega) c q
  by_contra! m
  exact neg (.inr (t.1 ▸ CodexBVecindad.posterior (mem_range.mpr (m.trans_lt u)) v))

theorem intervalo (l : 26*k≤J) (j : 0<J) (h : 312*J≤D)
    (w : ∀ x∈S, Escala D x ∧ Admite x ∧ ¬Serie (Modulo (52*J) (78*J)) x) :
    S.card*2^k≤(286*J+12)*2^D := by
  apply le_trans _ (CodexBVecindad.cuenta l (by omega : 78*J≤D))
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x p
  obtain ⟨e,t,a⟩ := w x p
  exact of_not_not (fun f=>a (afines (tipico t e j h f)))

end CodexBMayorParte
#print axioms CodexBMayorParte.despues_de_cima
#print axioms CodexBMayorParte.tipico
#print axioms CodexBMayorParte.intervalo
