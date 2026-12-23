import CodexBFiltroDeLaExcepcion

/- Codex B · Exclusión uniforme en la clase Z. En cada nodo de la
   búsqueda inversa conservamos la función afín en n, de modo que
   también quedan determinados el viajero y su fecha exacta. -/
namespace CodexBSoloDosRelevos
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero en unica)
open CodexBDosRelevos (X Y Z GX GY px py saleX saleY llegaX llegaY)
open CodexBFiltroDeLaExcepcion
open CodexBUmbralDeVentanas (despues)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes marcaR
variable {d i w x b n : ℕ}

theorem contiene (x b n : ℕ) : (x+b*n)%H∈serie x b := by
  let g := b.gcd H
  have a : g∣H := Nat.gcd_dvd_right _ _
  have l : 0<H := by decide
  have u := Nat.div_pos (Nat.le_of_dvd l a) (Nat.gcd_pos_of_pos_right b l)
  obtain ⟨s,e⟩ := (show g∣b from Nat.gcd_dvd_left _ _)
  refine List.mem_map.mpr ⟨(s*n)%(H/g),List.mem_range.mpr (Nat.mod_lt _ u),?_⟩
  have v : g*(s*n%(H/g))=b*n%H := by
    rw [←Nat.mul_mod_mul_left,Nat.mul_div_cancel' a,←mul_assoc,←e]
  change (x+g*(s*n%(H/g)))%H=_
  rw [v,Nat.add_mod_mod]

theorem nunca (p : viajero w) : marcaR ((iterar 16 w)%H)=false := by
  have g := List.all_eq_true.mp directo (w%589824) p
  let r := w%589824
  let t := w/589824
  have e : iterar 16 w=iterar 16 r+3^(2+peso 16 r)*t := by
    have a := (CodexBResiduoTrazo.avanza r 16 2 t).1
    exact (congrArg (iterar 16) (CodexBNudoDeV.origen (en p))).trans a
  rw [e]
  unfold excluye at g
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp g _ (contiene _ _ t)

theorem unico (p : viajero w) (h : iterar 16 w=x+b*n)
    (v : valido d x b=true) : (d=12 ∧ w=X n) ∨ (d=1 ∧ w=Y n) := by
  rw [valido,Bool.or_eq_true] at v
  rcases v with t|t
  · simp only [especial,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at t
    rcases t with ⟨⟨u,rfl⟩,rfl⟩|⟨⟨u,rfl⟩,rfl⟩
    · exact Or.inl ⟨u,unica p px (h.trans saleX.symm)⟩
    exact Or.inr ⟨u,unica p py (h.trans saleY.symm)⟩
  have a := nunca p
  rw [h] at a
  exact Bool.false_ne_true (a.symm.trans (List.all_eq_true.mp t _ (contiene _ _ n))) |>.elim

theorem resto (p : viajero w) (f : iterar (16+i) w=x+b*n) (u : b%3=0) : x%3≠0 := by
  have a := despues p (by omega : 0<16+i)
  rw [f,Nat.add_mod,Nat.mul_mod,u,zero_mul,Nat.zero_mod,add_zero] at a
  omega

theorem impar (u : b%3=0) (g : x%3=2) :
    (2*(x+b*n)-1)/3=(2*x-1)/3+2*b/3*n := by
  have f : 2*b/3*n*3=2*b*n := by
    rw [mul_right_comm,show 2*b/3*3=2*b by omega]
  rw [mul_add,←mul_assoc]
  omega

theorem inversa (p : viajero w) (f : iterar (16+i) w=x+b*n) (l : i≤d)
    (c : examina d x b=true) : (d=i+12 ∧ w=X n) ∨ (d=i+1 ∧ w=Y n) := by
  induction d generalizing i x b with
  | zero =>
    rw [examina,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,beq_iff_eq] at c
    have a := c.2.resolve_left (resto p f c.1)
    rw [show i=0 by omega] at f ⊢
    exact unico p f a
  | succ d ih =>
    rw [examina,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,beq_iff_eq] at c
    have a := c.2.resolve_left (resto p f c.1)
    rw [Bool.and_eq_true,Bool.and_eq_true] at a
    cases i with
    | zero => exact unico p f a.1.1
    | succ i =>
      have k : (d=i+12 ∧ w=X n) ∨ (d=i+1 ∧ w=Y n) := by
        rw [←Nat.add_assoc,sumar,iterar,iterar,T] at f
        split at f
        · apply ih _ (by omega : i≤d) a.1.2
          rw [mul_assoc 2 b]
          omega
        have q : (x+b*n)%3=2 := by omega
        rw [Nat.add_mod,Nat.mul_mod,c.1,zero_mul,Nat.zero_mod,add_zero] at q
        have g : x%3=2 := by omega
        have t := a.2
        rw [g] at t
        apply ih (x:=(2*x-1)/3) (b:=2*b/3) _ (by omega : i≤d) t
        rw [←impar c.1 g]
        omega
      rcases k with ⟨a,u⟩|⟨a,u⟩
      · exact Or.inl ⟨by omega,u⟩
      exact Or.inr ⟨by omega,u⟩

theorem exacta (p : viajero w) (l : i≤28) : iterar (16+i) w=Z n ↔
    (i=16 ∧ w=X n) ∨ (i=27 ∧ w=Y n) := by
  constructor
  · intro h
    rcases inversa (n:=n) p h l inverso with ⟨e,t⟩|⟨e,t⟩
    · exact Or.inl ⟨by omega,t⟩
    exact Or.inr ⟨by omega,t⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact llegaX
  exact llegaY

end CodexBSoloDosRelevos
#print axioms CodexBSoloDosRelevos.exacta
