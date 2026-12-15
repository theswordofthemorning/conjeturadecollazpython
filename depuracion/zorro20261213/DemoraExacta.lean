import ArbolDemora
namespace Franjas.Cuarta
open Salidas Reinicios AlturaVecinas Capas Plazos
set_option maxHeartbeats 7000000

def Cronologia (h n x : Nat) :=
  if 23<h then Sin 2 n x else if h=23 then ¬Sin 2 n x else True

def Lee : Nat → Nat → Nat → List Nat → Prop
  | 0,_,_,_ => True
  | h+1,n,x,w => x%2=w.headD 2 ∧ Cronologia h n (T x) ∧ Lee h n (T x) w.tail

theorem unoLeido {n x h t y : Nat} {b : Banda} (hn : 500≤n) (m : Marco n x y)
    (d : Dentro n x b) (e : x%81=t) (a : pruebaUno h t b) : Cronologia h n x := by
  have suelo := m.1
  unfold Cronologia
  unfold pruebaUno at a
  split
  · rename_i g
    simp only [g,↓reduceIte,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at a
    intro j hj u eq
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · rw [iterar] at eq
      omega
    rw [iterar,iterar] at eq
    rcases a with z|z
    · unfold T at eq; split at eq <;> omega
    have y := Nat.le_trans (Nat.mul_le_mul_right n z) d.1
    unfold T at eq; split at eq <;> omega
  rename_i g
  split
  · rename_i v
    rw [if_neg g,if_pos v] at a
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
    intro f
    have u := f 1 (by decide) ((2*x-1)/3) (by rw [iterar,iterar]; unfold T; split <;> omega)
    have y := Nat.le_trans d.2 (Nat.mul_le_mul_right n a.2)
    omega
  trivial

theorem lectura {n x y p q h z c t : Nat} {r : Banda} {w : List Nat} {bien : Bool}
    (hn : 500≤n) (hh : h≤41) (l : Llega n x y p q h) (f : Figura z c x y p q)
    (d : Dentro n x r) (b : x%81=t) (a : admite h z c t r w bien) :
    bien=true ∧ Lee h n x w := by
  induction h generalizing x y p q z c t r w bien with
  | zero =>
    simp only [admite,Bool.or_eq_true,decide_eq_true_eq] at a
    rcases a with a|a
    · have := antes l f a; omega
    exact ⟨a,trivial⟩
  | succ h ih =>
    simp only [admite,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
    obtain ⟨⟨hz,hc⟩,arcos⟩ := a
    have m : Marco n (T x) (T y) := l.1 1 (by omega)
    have f' := (forma hz hc f (marcha x) (marcha y) m).1
    have d' := cubre hn f' (marcha x) m d
    have b' := modular (x:=x) (Or.inl rfl : 4=4 ∨ 4=8)
    change x%3^4=t at b
    rw [b] at b'
    have arco := arcos (x%2) (by simp; omega)
    simp only [Una.dentroPaso f m,Bool.false_or,Bool.or_eq_true] at arco
    rcases arco with (u|u)|u
    · exact (imposible hn (sellar hn f' d' u) (avanza l)).elim
    · simp only [List.any_eq_true,Demora.contiene,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at u
      obtain ⟨v,hv,⟨⟨⟨⟨j,g⟩,lo⟩,hi⟩,pasos⟩⟩ := u
      have t' := Demora.demora hn (avanza l) hv (by rw [j,g]; exact f')
        ⟨Nat.le_trans (Nat.mul_le_mul_right n lo) d'.1,
         Nat.le_trans d'.2 (Nat.mul_le_mul_right n hi)⟩
      omega
    obtain ⟨ok,resto⟩ := ih (by omega) (avanza l) f' d' b' u
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨ok.1.1,ok.1.2,unoLeido hn m d' b' ok.2,resto⟩


theorem momento {n x h : Nat} {w : List Nat} (l : Lee h n x w)
    (j : Nat) (u : 0<j) (v : j≤h) : Cronologia (h-j) n (iterar j x) := by
  induction h generalizing x w j with
  | zero => omega
  | succ h ih =>
    rw [Lee] at l
    cases j with
    | zero => omega
    | succ j =>
      rw [iterar,Nat.succ_sub_succ_eq_sub]
      by_cases e : j=0
      · rw [e,iterar,Nat.sub_zero]; exact l.2.1
      exact ih l.2.2 j (by omega) (by omega)

theorem sumar (i j x : Nat) : iterar j (iterar i x)=iterar (i+j) x := by
  induction i generalizing x with
  | zero => simp [iterar]
  | succ i ih =>
    rw [iterar,ih,show i+1+j=i+j+1 by omega]
    rfl

theorem exacta {n i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 (i+41))
    (no : ¬Visita n i 1) (hay : Visita n i 4) (antes : ∀ j<i, ¬Visita n j 4) :
    Lee 41 n (iterar i n) palabra ∧ ¬Visita n (i+17) 1 ∧ Visita n (i+18) 1 := by
  obtain ⟨k,hk,g,f,c,_⟩ := necesaria hn l (by omega) no hay
  have ki : k=i := by
    have m := desdeMarca (Nat.le_refl k) c
    have : ¬k<i := fun v => antes k v m
    omega
  subst k
  have r := (residuo hn l).2.1
  have h0 := g.1
  have d := (conservar tablas.1 hn l (by omega) no i (by omega) (Nat.le_refl _)).2
  have v := d 1 (by decide) ((2*iterar i n-1)/3)
    (by have := f.2.1; rw [iterar,iterar]; unfold T; split <;> omega)
  have a := Una.desplazar81 l i (by omega)
  rw [show i+41-i=41 by omega] at a
  have e := (lectura (by omega : 500≤n) (Nat.le_refl _) a
    (by simp [Figura,g.2.1.1,g.2.1.2.1]) (by unfold Dentro; dsimp; have := f.2.2; omega)
    f.2.1 arbol).2
  refine ⟨e,?_,?_⟩
  · rintro ⟨j,b,k,u,x,o,p,y⟩
    by_cases t : j≤i
    · exact no ⟨j,t,k,u,x,o,p,y⟩
    have z := momento e (j-i) (by omega) (by omega)
    rw [sumar,show i+(j-i)=j by omega,Cronologia,if_pos (by omega)] at z
    have := z k (by omega) x y
    omega
  apply Classical.byContradiction
  intro ausente
  have z := momento e 18 (by decide) (by decide)
  rw [sumar] at z
  have u := (conservar tablas.1 hn l (by omega) ausente (i+18) (by omega) (Nat.le_refl _)).2
  change ¬Sin 2 n (iterar (i+18) n) at z
  change Sin 4 n (iterar (i+18) n) at u
  exact z (fun j b => u j (by omega))

#print axioms exacta

end Franjas.Cuarta
