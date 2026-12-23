import CodexBFlechaAfin

/- Codex B · La primera cima par también tiene una ley afín.
   A continuación se usa su cota para elegir un máximo posterior. -/
namespace CodexBCimaAfin
open Filter Salidas Reinicios CodexBEntorno CodexBCima CodexBFlechaAfin
variable {x y a b : ℕ} {F : ℕ → ℕ}

theorem impar (s : Sube x y) :
    ∃ i, ∀ r, Sube (x+2^i*r) (y+3^i*r) ∧ iterar i (x+2^i*r)=y+3^i*r := by
  induction s with
  | aqui z => exact ⟨0,fun _=>⟨.aqui _,rfl⟩⟩
  | @mas z v p _ ih =>
    obtain ⟨i,h⟩ := ih
    refine ⟨i+1,?_⟩
    intro r
    have a := h (3*r)
    rw [mul_left_comm (2^i) 3,←mul_assoc (3^i),←pow_succ] at a
    have t : (z+2^(i+1)*r)%2=1 := by rw [pow_succ',mul_assoc];omega
    have u : T (z+2^(i+1)*r)=T z+3*(2^i*r) := by
      rw [pow_succ',mul_assoc]
      simpa [peso,p,iterar] using (alzar 1 z (2^i*r)).1
    exact ⟨.mas t (by rw [u];exact a.1),by rw [iterar,u];exact a.2⟩

theorem cima_afin (x : ℕ) : Afin cima x (cima x) := by
  obtain ⟨s,r⟩ := correcta x
  obtain ⟨i,h⟩ := impar s
  refine ⟨2^i*2,3^i*2,(dos i).prod (dos 1),(tres i).prod (dos 1),
    ⟨i,0,fun t=>by rw [mul_assoc,mul_assoc];exact (h (2*t)).2⟩,?_⟩
  intro t _
  rw [mul_assoc,mul_assoc]
  have g : (cima x+3^i*(2*t))%2=0 := by rw [mul_left_comm (3^i)];omega
  exact fin_unico (correcta _).1 (h _).1 (correcta _).2 g

theorem acotada (h : Afin F x y) : ∃ C, 0<C ∧ ∀ᶠ d in cerca, F (x+d)≤C*(x+d) := by
  obtain ⟨a,b,p,q,_,w⟩ := h
  refine ⟨y+b,by have := q.pos;omega,multiples p ?_⟩
  intro t l
  have v : t≤x+a*t := (Nat.le_mul_of_pos_left _ p.pos).trans (Nat.le_add_left _ _)
  have r := Nat.le_mul_of_pos_right y (l.trans_le v)
  rw [w _ l,add_mul]
  exact Nat.add_le_add r (Nat.mul_le_mul_left b v)

end CodexBCimaAfin

#print axioms CodexBCimaAfin.cima_afin
#print axioms CodexBCimaAfin.acotada
