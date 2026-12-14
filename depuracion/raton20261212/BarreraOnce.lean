/- Ningún prefijo equilibrado para las trece fases difíciles y los representantes de −472 y −88.
   Las excepciones con pendientes distintas se estudian por separado. -/
import FuegoOnce
namespace Fuego

def dificiles : List Nat := [1,5,7,10,17,25,55,41,61,91,136,68,34,472,88]
def origen (h d : Nat) := (9^d*(4*h-1)+1)/4

def Igual (h d i : Nat) := (huella i h).1=(huella i (origen h d)).1 ∧
    (huella i h).2=(huella i (origen h d)).2+2*d

theorem partir (i j h : Nat) :
    huella (i+j) h = ((huella j (huella i h).1).1,
        (huella j (huella i h).1).2 + (huella i h).2) := by
  induction i generalizing h with
  | zero => simp [huella]
  | succ i ih =>
    rw [Nat.succ_add,huella,ih,huella]
    simp [Nat.add_assoc]

theorem persiste {h d i : Nat} (he : Igual h d i) (j : Nat) : Igual h d (i+j) := by
  obtain ⟨hx,hy⟩ := he
  unfold Igual
  rw [partir,partir i j (origen h d),hx,hy]
  simp [Nat.add_assoc]

def Cerrado (h : Nat) := (huella 33 (huella 176 h).1).1=(huella 176 h).1

theorem vuelve {h : Nat} (hc : Cerrado h) (n : Nat) :
    (huella (176+33*n) h).1=(huella 176 h).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,partir (176+33*n)]
    simp only [ih]
    exact hc

theorem imposible {h d : Nat} (ha : Cerrado h) (hb : Cerrado (origen h d))
    (hne : ¬Igual h d 176) (i : Nat) : ¬Igual h d i := by
  intro he
  apply hne
  have hf := persiste he (176+32*i)
  rw [show i+(176+32*i)=176+33*i by omega] at hf
  have hh := hf.1
  rw [vuelve ha, vuelve hb] at hh
  refine ⟨hh,?_⟩
  have ht := hf.2
  rw [partir 176,partir 176 (33*i) (origen h d),hh] at ht
  simp only at ht
  omega

instance (h : Nat) : Decidable (Cerrado h) := by unfold Cerrado; infer_instance
instance (h d i : Nat) : Decidable (Igual h d i) := by unfold Igual; infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

theorem tabla : ∀ h ∈ dificiles, ∀ j : Fin 7, Cerrado h ∧
    Cerrado (origen h (j.val+1)) ∧ ¬Igual h (j.val+1) 176 := by decide +kernel

theorem barrera {h d : Nat} (hh : h ∈ dificiles) (hd : 1≤d) (hu : d≤7)
    (i : Nat) : ¬Igual h d i := by
  obtain ⟨ha,hb,hn⟩ := tabla h hh ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel hd] at hb hn
  exact imposible ha hb hn i

#print axioms tabla
#print axioms barrera

open Salidas SieteRelojes

def maximo : Nat → Nat → Nat
  | 0,h => h
  | e+1,h => max h (maximo e (U h))

theorem acotar {i e : Nat} (h : Nat) (hi : i≤e) :
    (huella i h).1≤maximo e h := by
  induction e generalizing i h with
  | zero =>
    rw [show i=0 by omega]
    simp [huella,maximo]
  | succ e ih =>
    rw [maximo]
    cases i with
    | zero => exact Nat.le_max_left _ _
    | succ i => exact Nat.le_trans (ih (U h) (by omega : i≤e)) (Nat.le_max_right _ _)

theorem tope {h : Nat} (hc : Cerrado h) (i : Nat) : (huella i h).1≤maximo 209 h := by
  by_cases hi : i≤209
  · exact acotar h hi
  let a := (i-176)/33
  let b := (i-176)%33
  have hi' : i=176+33*a+b := by unfold a b; omega
  rw [hi',partir (176+33*a) b]
  have ht := acotar h (show 176+b≤209 by unfold b; omega)
  rw [partir 176 b] at ht
  simp only [vuelve hc]
  exact ht

theorem limites : ∀ h ∈ dificiles, ∀ j : Fin 7, maximo 209 h<2^33 ∧
    maximo 209 (origen h (j.val+1))<2^33 := by decide +kernel

theorem exponentes {a b s p : Nat} (he : 2^a*3^s=2^b*3^p) : a=b ∧ s=p := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      simp at he
      rcases (show s<p ∨ s=p ∨ p<s by omega) with h|h|h
      · have := Nat.pow_lt_pow_right (by decide : 1<3) h; omega
      · exact ⟨rfl,h⟩
      · have := Nat.pow_lt_pow_right (by decide : 1<3) h; omega
    | succ b =>
      have h := congrArg (· % 2) he
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_mod,Nat.pow_succ',Nat.mul_assoc] at h
      simp at h
  | succ a ih =>
    cases b with
    | zero =>
      have h := congrArg (· % 2) he.symm
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_mod,Nat.pow_succ',Nat.mul_assoc] at h
      simp at h
    | succ b =>
      rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 2 (2^b)] at he
      obtain ⟨h,g⟩ := ih (Nat.mul_left_cancel (by decide : 0<2) he)
      exact ⟨by omega,g⟩

theorem forma {h d : Nat} (hh : 0<h) : 4*origen h d=9^d*(4*h-1)+1 := by
  have ha : 9^d*(4*h-1)%4=3 := by
    rw [Nat.mul_mod,Nat.pow_mod]; simp; omega
  unfold origen
  omega

#print axioms limites
#print axioms exponentes


theorem prefijo {h d x A t i j : Nat} (hh : h ∈ dificiles) (hd : 1≤d)
    (hu : d≤7) (hx : x+h=2^A*t) (ht : 0<t) (hi : i+33≤A) (hj : j+33≤A) :
    iterar i x≠iterar j (destino x d) := by
  intro he
  have hp : 0<h := by
    have hpos : ∀ r ∈ dificiles, 0<r := by decide
    exact hpos h hh
  obtain ⟨ha,hb,_⟩ := tabla h hh ⟨d-1,by omega⟩
  obtain ⟨hma,hmb⟩ := limites h hh ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel hd] at hb hmb
  have h1 := Nat.lt_of_le_of_lt (tope ha i) hma
  have h2 := Nat.lt_of_le_of_lt (tope hb j) hmb
  have dividir (r : Nat) (hr : r+33≤A) :
      x+h=2^r*(2^(A-r-33)*(2^33*t)) := by
    rw [←Nat.mul_assoc (2^(A-r-33)),←Nat.pow_add,←Nat.mul_assoc,←Nat.pow_add,
      show r+(A-r-33+33)=A by omega,hx]
  have hi' := imitar i h x _ (dividir i hi)
  have hj' := visitante (d:=d) (datos (e:=j) (h:=origen h d)
    (b:=(huella j (origen h d)).1) (s:=(huella j (origen h d)).2) rfl)
    (forma hp) hp (dividir j hj)
  rw [he, Nat.mul_left_comm, ←Nat.mul_assoc] at hi'
  rw [Nat.mul_left_comm, ←Nat.mul_assoc] at hj'
  have ht' := Nat.le_mul_of_pos_right (2^33) ht
  have eq : (huella i h).1=(huella j (origen h d)).1 := by
    have hf := congrArg (· % (2^33*t)) hi'
    have hg := congrArg (· % (2^33*t)) hj'
    rw [Nat.mul_mod_left,Nat.add_mod,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 ht')] at hf
    rw [Nat.mul_mod_left,Nat.add_mod,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h2 ht')] at hg
    have hmod := Nat.mod_lt (iterar j (destino x d)) (by omega : 0<2^33*t)
    have corta (w : Nat) (hw : w<2^33)
        (hs : (iterar j (destino x d)%(2^33*t)+w)%(2^33*t)=0) :
        iterar j (destino x d)%(2^33*t)+w=0 ∨
        iterar j (destino x d)%(2^33*t)+w=2^33*t := by
      have hd' := Nat.dvd_iff_mod_eq_zero.mpr hs
      obtain ⟨r,hr⟩ := hd'
      rcases (show r=0 ∨ r=1 ∨ 2≤r by omega) with h|h|h
      · rw [hr,h]; simp
      · rw [hr,h]; simp
      have := Nat.mul_le_mul_left (2^33*t) h
      omega
    have := corta _ h1 hf
    have := corta _ h2 hg
    omega
  rw [eq] at hi'
  have heq := exponentes (Nat.mul_right_cancel (by omega : 0<2^33*t)
    (hi'.symm.trans hj'))
  have hij : i=j := by omega
  subst j
  exact barrera hh hd hu i ⟨eq,heq.2⟩

#print axioms prefijo
end Fuego
