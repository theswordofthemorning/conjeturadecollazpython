/- Dos entradas contiguas, una reunión prescrita y exclusión de atajos. -/
import AlturaTerminal
namespace Demora
open Salidas Copa

theorem pares (l u : Nat) :
    iterar (2*l) (4^l*u+1)=3^l*u+1 ∧ iterar (2*l) (4^l*u+2)=3^l*u+2 := by
  induction l generalizing u with
  | zero => simp [iterar]
  | succ l ih =>
    let w := 4^l*u
    have h1 : iterar 2 (4*w+1)=3*w+1 := by
      simp only [iterar]
      rw [paso (x:=4*w+1) (6*w+2) (by omega),paso (3*w+1) (by omega)]
    have h2 : iterar 2 (4*w+2)=3*w+2 := by
      simp only [iterar]
      rw [paso (x:=4*w+2) (2*w+1) (by omega),paso (3*w+2) (by omega)]
    rw [show 2*(l+1)=2+2*l by omega, sumar 2, sumar 2 (2*l) (4^(l+1)*u+2),
        show 4^(l+1)*u=4*w by rw [Nat.pow_succ',Nat.mul_assoc],
        h1,h2,show 3*w=4^l*(3*u) from Nat.mul_left_comm _ _ _, Nat.pow_succ 3,Nat.mul_assoc]
    exact ih (3*u)

def Final (r z M : Nat) :=
  iterar r z ≠ iterar r (z+1) ∧
  iterar (r+1) z=M ∧ iterar (r+1) (z+1)=M

theorem ultimos (l u M : Nat) (he : 3^(l+1)*u+7=8*M) :
    Final (2*l+2) (4^l*u+1) M := by
  rw [Nat.pow_succ',Nat.mul_assoc] at he
  have h1 : 3^l*u=8*((3^l*u)/8)+3 := by omega
  let a := (3^l*u)/8
  have h2 : iterar 2 (3^l*u+1)=2*a+1 := by
    simp only [iterar]
    unfold a
    rw [paso (x:=3^l*u+1) (4*(3^l*u/8)+2) (by omega),paso (2*(3^l*u/8)+1) (by omega)]
  have h3 : iterar 2 (3^l*u+2)=6*a+4 := by
    simp only [iterar]
    unfold a
    rw [paso (x:=3^l*u+2) (12*(3^l*u/8)+8) (by omega),paso (6*(3^l*u/8)+4) (by omega)]
  have h4 : M=3*a+2 := by unfold a; omega
  have ha := (pares l u).1
  have hb := (pares l u).2
  unfold Final
  rw [show 4^l*u+1+1=4^l*u+2 by omega,
    sumar (2*l+2) 1, sumar (2*l+2) 1 (4^l*u+2), sumar (2*l) 2,
    sumar (2*l) 2 (4^l*u+2), ha,hb,h2,h3]
  simp only [iterar]
  exact ⟨by omega,paso _ (by omega),paso _ (by omega)⟩

#print axioms ultimos

theorem cuatro (l u M : Nat) (he : 3^(l+2)*u+23=16*M) :
    Final (2*l+3) (4^l*u+1) M := by
  rw [Nat.pow_add 3 l 2, Nat.mul_comm (3^l), Nat.mul_assoc] at he
  let a := 3^l*u/16
  have h1 : 3^l*u=16*a+1 := by unfold a; omega
  have h2 : iterar 3 (3^l*u+1)=6*a+1 := by
    rw [h1]
    simp only [iterar]
    rw [paso (x:=16*a+1+1) (8*a+1) (by omega), paso (x:=8*a+1) (12*a+2) (by omega),
      paso (6*a+1) (by omega)]
  have h3 : iterar 3 (3^l*u+2)=18*a+4 := by
    rw [h1]
    simp only [iterar]
    rw [paso (x:=16*a+1+2) (24*a+5) (by omega), paso (x:=24*a+5) (36*a+8) (by omega),
      paso (18*a+4) (by omega)]
  have h4 : M=9*a+2 := by omega
  obtain ⟨ha,hb⟩ := pares l u
  unfold Final
  rw [show 4^l*u+1+1=4^l*u+2 by omega,
    sumar (2*l+3) 1, sumar (2*l+3) 1 (4^l*u+2), sumar (2*l) 3,
    sumar (2*l) 3 (4^l*u+2), ha,hb,h2,h3]
  simp only [iterar]
  exact ⟨by omega,paso _ (by omega),paso _ (by omega)⟩

theorem elegir (s a b : Nat) (ha : a%2=1) (hb : 0<b) :
    ∃ t w : Nat, 0<w ∧ b+a*t=2^s*w := by
  induction s generalizing b with
  | zero => exact ⟨0,b,hb,by simp⟩
  | succ s ih =>
    let r := b%2
    have he : (b+a*r)%2=0 := by
      unfold r
      rcases (show b%2=0 ∨ b%2=1 by omega) with h|h <;> rw [h] <;> simp <;> omega
    obtain ⟨t,w,hw,ht⟩ := ih ((b+a*r)/2) (by omega)
    refine ⟨r+2*t,w,hw,?_⟩
    rw [Nat.mul_add,Nat.mul_left_comm a 2,Nat.pow_succ',Nat.mul_assoc 2,←ht]
    omega

theorem construir_base (l z f v0 p q d r : Nat) (hz : 1<z) (hp : 0<p) (hq : q%3≠0)
    (h : ∀ u M, 3^p*u+q=2^d*M → Final r (4^l*u+1) M) :
    ∃ v M, v0≤v ∧ 2<M ∧ Llega M ∧ Final r (z+15*3^f*v) M := by
  let c := 15*3^f
  have hc : c%2=1 := by unfold c; rw [Nat.mul_mod,Nat.pow_mod]; simp
  obtain ⟨s,b,hb,hs⟩ := elegir (2*l) c (z+c*v0-1) hc (by omega)
  rw [Nat.pow_mul, show 2^2=4 by decide] at hs
  have ho : (3^p*c)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,hc]; simp
  obtain ⟨t,w,hw,ht⟩ := elegir d (3^p*c) (3^p*b+q) ho (by omega)
  have he : 3^p*(b+c*t)+q=2^d*w := by
    rw [Nat.mul_add,← Nat.mul_assoc (3^p) c]; omega
  have hw3 : w%3≠0 := by
    intro h0
    have hg : 2^d*w%3=0 := by rw [Nat.mul_mod,h0]; simp
    have hr : 3^p*(b+c*t)%3=0 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
      rw [Nat.pow_succ', Nat.mul_assoc]; omega
    omega
  obtain ⟨j,hM,hl⟩ := Altura.sitio (p+f) w hw3
  let t' := t+2^d*j
  refine ⟨v0+s+4^l*t',_,by omega,hM,hl,?_⟩
  have hz' : z+c*(v0+s+4^l*t')=4^l*(b+c*t')+1 := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm c (4^l),Nat.mul_add (4^l) b]
    omega
  rw [hz']
  apply h
  have hc' : 3^p*c=15*3^(p+f) := by
    unfold c; rw [Nat.mul_left_comm (3^p),Nat.pow_add]
  unfold t'
  rw [Nat.mul_add c,← Nat.add_assoc b, Nat.mul_add (3^p), Nat.mul_add (2^d),
      ← Nat.mul_assoc (3^p) c, hc', Nat.mul_left_comm (15*3^(p+f)) (2^d)]
  omega

theorem construir (r z f v0 : Nat) (hr : 2≤r) (hz : 1<z) :
    ∃ v M, v0≤v ∧ 2<M ∧ Llega M ∧ Final r (z+15*3^f*v) M := by
  let l := (r-2)/2
  rcases (show r=2*l+2 ∨ r=2*l+3 by unfold l; omega) with he|he
  · rw [he]
    exact construir_base l z f v0 (l+1) 7 3 _ hz (by omega) (by decide) (ultimos l)
  · rw [he]
    exact construir_base l z f v0 (l+2) 23 4 _ hz (by omega) (by decide) (cuatro l)

#print axioms construir

theorem sin_retorno {M : Nat} (hm : 2<M) (hl : Llega M)
    (p : Nat) (hp : 0<p) (he : iterar p M=M) : False := by
  obtain ⟨t,ht⟩ := hl
  have repetir (k : Nat) : iterar (k*p) M=M := by
    induction k with
    | zero => simp [iterar]
    | succ k ih => rw [Nat.succ_mul, sumar,ih,he]
  have uno (k : Nat) : iterar k 1=1 ∨ iterar k 1=2 := by
    induction k with
    | zero => left; rfl
    | succ k ih => rw [sumar]; rcases ih with h|h <;> rw [h] <;> decide
  have hg := repetir t
  have hgt := Nat.le_mul_of_pos_right t hp
  rw [show t*p=t+(t*p-t) by omega, sumar,ht] at hg
  have := uno (t*p-t)
  omega

theorem solo {x M a b : Nat} (hm : 2<M) (hl : Llega M)
    (ha : iterar a x=M) (hb : iterar b x=M) : a=b := by
  by_cases he : a=b
  · exact he
  rcases (show a<b ∨ b<a by omega) with hc|hc
  · apply False.elim
    apply sin_retorno hm hl (b-a) (by omega)
    rw [←ha,←sumar,show a+(b-a)=b by omega,hb,ha]
  apply False.elim
  apply sin_retorno hm hl (a-b) (by omega)
  rw [←hb,←sumar,show b+(a-b)=a by omega,ha,hb]

def Primero (x y i j M : Nat) :=
  iterar i x=M ∧ iterar j y=M ∧
  ∀ r s, iterar r x=iterar s y → i≤r ∧ j≤s

theorem anterior {x y a b M : Nat} (hm : 2<M) (hl : Llega M)
    (hd : iterar a x≠iterar b y) (hx : iterar (a+1) x=M) (hy : iterar (b+1) y=M)
    (r s : Nat) (he : iterar r x=iterar s y) : a+1≤r := by
  by_cases hr : a+1≤r
  · exact hr
  have h1 : iterar (s+(a+1-r)) y=M := by
    rw [sumar,←he,←sumar,show r+(a+1-r)=a+1 by omega,hx]
  have h2 := solo hm hl h1 hy
  apply False.elim
  apply hd
  have hu := congrArg (iterar (a-r)) he
  rwa [←sumar,←sumar,show r+(a-r)=a by omega,show s+(a-r)=b by omega] at hu

theorem unico {x y a b M : Nat} (hm : 2<M) (hl : Llega M)
    (hd : iterar a x≠iterar b y) (hx : iterar (a+1) x=M) (hy : iterar (b+1) y=M) :
    Primero x y (a+1) (b+1) M := by
  exact ⟨hx,hy,fun r s he => ⟨anterior hm hl hd hx hy r s he,
    anterior hm hl (Ne.symm hd) hy hx s r he.symm⟩⟩

#print axioms unico

theorem consecutivos {r z x y a b M : Nat} (hm : 2<M) (hl : Llega M)
    (hf : Final r z M)
    (hs : (iterar a x=z ∧ iterar b y=z+1) ∨ (iterar a x=z+1 ∧ iterar b y=z)) :
    Primero x y (a+r+1) (b+r+1) M := by
  obtain ⟨hd,hz,hz'⟩ := hf
  apply unico hm hl
  · rw [sumar, sumar b]
    rcases hs with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,g]
    · exact hd
    · exact Ne.symm hd
  · rw [Nat.add_assoc,sumar]
    rcases hs with h|h <;> rw [h.1]
    · exact hz
    · exact hz'
  · rw [Nat.add_assoc,sumar]
    rcases hs with h|h <;> rw [h.2]
    · exact hz'
    · exact hz

#print axioms consecutivos
end Demora
