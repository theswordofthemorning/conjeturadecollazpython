/- Ratón y Leonas. Qué permite el presupuesto de una rama de entradas impares. -/
import AlturaVecinas
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5000000

theorem cantidad (j m : Nat) : peso j m ≤ j := by
  induction j with
  | zero => simp [peso]
  | succ j ih =>
    rw [(ultimo j m).2]
    omega

theorem ultimoImpar {j m : Nat} (a : 0 < peso j m) :
    ∃ k d, j = k+1+d ∧ peso j m = peso k m + 1 ∧
      3*iterar k m+1 = 2^(d+1)*iterar j m := by
  induction j with
  | zero => simp [peso] at a
  | succ j ih =>
    rw [(ultimo j m).2] at a
    rw [(ultimo j m).1,(ultimo j m).2]
    rcases marcha (iterar j m) with ⟨b,c⟩|⟨b,c⟩
    · obtain ⟨k,d,h,g,t⟩ := ih (by omega)
      refine ⟨k,d+1,by omega,by omega,?_⟩
      rw [t,Nat.pow_succ _ (d+1),Nat.mul_assoc,← c]
    · exact ⟨j,0,rfl,by omega,c⟩

theorem seis {y x u v d f g : Nat} (r : y%27 = 26) (t : 1 ≤ d) (s : d+f+g ≤ 6)
    (a : 3*x+1=2^(d+1)*y) (b : 3*u+1=2^(f+1)*x) (c : 3*v+1=2^(g+1)*u) :
    False := by
  have hd : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
  rcases hd with h|h|h|h|h|h <;> subst d <;> simp only [Nat.reduceAdd,Nat.reducePow] at a <;> try omega
  all_goals
    have hf : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 := by omega
    rcases hf with h|h|h|h|h <;> subst f <;> simp only [Nat.reduceAdd,Nat.reducePow] at b <;> try omega
  all_goals
    have hg : g=0 ∨ g=1 := by omega
    rcases hg with h|h <;> subst g <;> simp only [Nat.reduceAdd,Nat.reducePow] at c <;> omega

theorem ultimoForzado {j m : Nat} (r : iterar j m%27=26)
    (p : 3 ≤ peso j m) (q : j ≤ peso j m+6) :
    ∃ k, j=k+1 ∧ peso j m=peso k m+1 ∧ 3*iterar k m+1=2*iterar j m := by
  obtain ⟨a,d,da,pa,ha⟩ := ultimoImpar (show 0 < peso j m by omega)
  by_cases e : d=0
  · subst d
    exact ⟨a,da,pa,ha⟩
  obtain ⟨b,f,db,pb,hb⟩ := ultimoImpar (show 0 < peso a m by omega)
  obtain ⟨c,g,dc,pc,hc⟩ := ultimoImpar (show 0 < peso b m by omega)
  have := cantidad c m
  exact (seis r (by omega : 1 ≤ d) (by omega : d+f+g ≤ 6) ha hb hc).elim

def Alcanza (h p y m j : Nat) : Prop :=
  iterar j m=y ∧ peso j m≤p ∧ 2^j*3^(p-peso j m)≤9*2^h

theorem grande (h : Nat) (hh : 19≤h) : 9*2^h < 3^(h-5) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hh
  clear hh
  induction k with
  | zero => decide
  | succ k ih =>
    let h := 19+k
    have hh : 19≤h := by omega
    change 9*2^h < 3^(h-5) at ih
    change 9*2^(h+1) < 3^(h+1-5)
    rw [show h+1-5=h-5+1 by omega, Nat.pow_succ, Nat.pow_succ]
    omega

theorem presupuesto {h p j m : Nat} (hh : 19≤h) (hp : h≤p+3)
    (w : peso j m≤p) (c : 2^j*3^(p-peso j m)≤9*2^h) :
    3 ≤ peso j m ∧ j ≤ peso j m+6 := by
  constructor
  · apply Classical.byContradiction
    intro hu
    have u := Nat.pow_le_pow_right (n:=3) (by decide) (show h-5≤p-peso j m by omega)
    have v := Nat.le_mul_of_pos_left (3^(p-peso j m)) (Nat.two_pow_pos j)
    have := grande h hh
    omega
  · have u := Nat.pow_le_pow_left (by decide : 2≤3) (p-peso j m)
    have v := Nat.le_trans (Nat.mul_le_mul_left _ u) c
    rw [← Nat.pow_add] at v
    apply Classical.byContradiction
    intro hu
    have t := Nat.pow_le_pow_right (n:=2) (by decide) (show h+4≤j+(p-peso j m) by omega)
    rw [Nat.pow_add,show 2^4=16 by decide] at t
    have := Nat.two_pow_pos h
    omega

theorem retrocede {h p y x m j : Nat} (hh : 19≤h+1) (hp : h≤p+3) (r : y%27=26)
    (impar : 3*x+1=2*y) (visita : Alcanza (h+1) (p+1) y m j) :
    ∃ k, j=k+1 ∧ Alcanza h p x m k := by
  obtain ⟨igual,w,c⟩ := visita
  have q := presupuesto hh (by omega : h+1≤p+1+3) w c
  obtain ⟨k,hk,pk,ek⟩ := ultimoForzado (by rw [igual]; exact r : iterar j m%27=26) q.1 q.2
  subst j
  refine ⟨k,rfl,by omega,by omega,?_⟩
  rw [pk,Nat.add_sub_add_right,Nat.pow_succ',Nat.mul_assoc, Nat.pow_succ _ h] at c
  omega

def Cerrada (n h p x : Nat) : Prop :=
  (∀ m j, Alcanza h p x m j → m=n ∧ j=h) ∧
  (∀ m j, ¬Alcanza h (p+1) (3*x+2) m j)

theorem propaga {n h p x : Nat} (hh : 18≤h) (hp : h≤p+3)
    (a : x%9=8) (b : x%2=1) (base : Cerrada n h p x) :
    Cerrada n (h+1) (p+1) (T x) := by
  have t : 3*x+1=2*T x := by unfold T; split <;> omega
  have r : T x%27=26 := by omega
  constructor
  · intro m j visita
    obtain ⟨k,hk,c⟩ := retrocede (by omega) hp r t visita
    have u := base.1 m k c
    omega
  · intro m j visita
    obtain ⟨k,_,c⟩ := retrocede (by omega : 19≤h+1) (by omega : h≤p+1+3)
      (by omega : (3*T x+2)%27=26) (by omega : 3*(3*x+2)+1=2*(3*T x+2)) visita
    exact base.2 m k c

theorem todaRama {n h p x : Nat} (hh : 18≤h) (hp : h≤p+3)
    (a : x%9=8) (base : Cerrada n h p x)
    (s : Nat) (bits : ∀ t<s, iterar t x%2=1) :
    Cerrada n (h+s) (p+s) (iterar s x) := by
  induction s generalizing h p x with
  | zero => exact base
  | succ s ih =>
    have b : x%2=1 := bits 0 (by omega)
    have u := propaga hh hp a b base
    rw [show h+s.succ=h+1+s by omega,show p+s.succ=p+1+s by omega,iterar]
    exact ih (by omega) (by omega) (by unfold T; split <;> omega) u
      (fun t ht => bits (t+1) (by omega))

#print axioms ultimoImpar
#print axioms seis
#print axioms ultimoForzado
#print axioms presupuesto
#print axioms retrocede
#print axioms propaga
#print axioms todaRama
end RamaImpar
