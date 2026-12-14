/- Lectura hacia atrás de las últimas 22 entradas de una primera fusión. -/
import PrefijoVecinas
import FinalDatos
namespace Franjas
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def contiene (w : Fila) (z c : Nat) (r : Banda) : Bool :=
  w.z == z && w.c == c && w.r.1 ≤ r.1 && r.2 ≤ w.r.2

def pasa (w : Fila) (a : Nat) : Bool :=
  let j := indice w.z w.c a
  let d := distancia w.z w.c a
  let s := mover j a w.r
  tapa j d s || vivas.any (fun v => contiene v j d s)

def vale (w : Fila) : Bool :=
  (w.z ≤ 4) && (w.c != 0 || w.z == 1) &&
  (w.c == 0 || (pasa w 0 && pasa w 1))

theorem adelante : vivas.all vale = true := by decide +kernel

def admite (k : Nat) (w : Fila) (a : Nat) : Bool :=
  let m := objetivo k
  let b := (a+w.c)%2
  let d := objetivo (k+1)
  (w.c == 0 || indice w.z w.c a != m.z || distancia w.z w.c a != m.c ||
   3^a*w.r.1 > 2*m.r.2 || 3^a*w.r.2+a < 2*m.r.1) ||
  (w.z == d.z && w.c == d.c && izquierda[21-k]? == some a &&
   derecha[21-k]? == some b &&
   (d.r.1 ≤ w.r.1 || 3^a*d.r.1+a ≤ 2*m.r.1) &&
   (w.r.2 ≤ d.r.2 || 2*m.r.2 ≤ 3^a*d.r.2))

def regreso (k : Nat) : Bool := vivas.all fun w => admite k w 0 && admite k w 1

set_option maxHeartbeats 15000000 in
theorem atras : (List.range 22).all regreso = true := by decide +kernel

def Estado (w : Fila) (n x y p q : Nat) : Prop :=
  w ∈ vivas ∧ Figura w.z w.c x y p q ∧ Dentro n x w.r

theorem siguiente {w : Fila} {n x y p q h : Nat} (hn : 500 ≤ n)
    (e : Estado w n x y p q) (l : Llega n x y p q (h+1)) (ne : x≠y) :
    ∃ v, Estado v n (T x) (T y) (p+x%2) (q+y%2) ∧
      v.z = indice w.z w.c (x%2) ∧ v.c = distancia w.z w.c (x%2) ∧ 0<w.c ∧
      y%2=(x%2+w.c)%2 := by
  obtain ⟨hw,f,g⟩ := e
  have a := List.all_eq_true.mp adelante w hw
  simp only [vale,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
             decide_eq_true_eq] at a
  have hc : 0<w.c := by
    by_cases j : w.c=0
    · have j' : w.z=1 := by omega
      simp [Figura,j,j'] at f
      omega
    · omega
  have hm : Marco n (T x) (T y) := l.1 1 (by omega)
  have f' := (forma a.1.1 hc f (marcha x) (marcha y) hm).1
  have t' := cubre hn f' (marcha x) hm g
  have par : y%2=(x%2+w.c)%2 := by
    have j : w.z=0 ∨ w.z=1 ∨ w.z=2 ∨ w.z=3 ∨ w.z=4 := by omega
    rcases j with j|j|j|j|j <;> simp [Figura,j] at f <;> omega
  have paso' : pasa w (x%2) := by
    rcases a.2 with b|b
    · omega
    rcases Nat.mod_two_eq_zero_or_one x with r|r
    · exact r.symm ▸ b.1
    · exact r.symm ▸ b.2
  simp only [pasa,Bool.or_eq_true,List.any_eq_true,contiene,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at paso'
  rcases paso' with s|⟨v,hv,⟨⟨j,d⟩,u⟩,b⟩
  · exact (imposible hn (sellar hn f' t' s) (avanza l)).elim
  · refine ⟨v,⟨hv,by rw [j,d]; exact f',?_⟩,j,d,hc,par⟩
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right n u) t'.1,
      Nat.le_trans t'.2 (Nat.mul_le_mul_right n b)⟩

def Ubicado (k : Nat) (w : Fila) (n x : Nat) :=
  w.z = (objetivo k).z ∧ w.c = (objetivo k).c ∧ Dentro n x (objetivo k).r

theorem retro {w v : Fila} {k n x y p q : Nat} (hn : 500 ≤ n) (hk : k<22)
    (e : Estado w n x y p q) (j : v.z = indice w.z w.c (x%2))
    (d : v.c = distancia w.z w.c (x%2)) (hc : 0<w.c) (par : y%2=(x%2+w.c)%2)
    (t : Ubicado k v n (T x)) :
    Ubicado (k+1) w n x ∧ izquierda[21-k]? = some (x%2) ∧ derecha[21-k]? = some (y%2) := by
  have f := List.all_eq_true.mp (List.all_eq_true.mp atras k (List.mem_range.mpr hk)) w e.1
  have g : admite k w (x%2) := by
    rcases Nat.mod_two_eq_zero_or_one x with r|r
    · rw [r]; exact (Bool.and_eq_true_iff.mp f).1
    · rw [r]; exact (Bool.and_eq_true_iff.mp f).2
  simp only [admite,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at g
  obtain ⟨j',d',u,r⟩ := t
  have se := e.2.2
  unfold Dentro at se
  have xi := marcha x
  rcases g with neg|⟨⟨⟨⟨⟨ez,ec⟩,iz⟩,de⟩,inf⟩,sup⟩
  · rcases neg with (((a|a)|a)|a)|a
    · omega
    · omega
    · omega
    · have hh := Nat.mul_lt_mul_of_pos_right a (show 0<n by omega)
      rcases xi with ⟨ix,ex⟩|⟨ix,ex⟩ <;>
        simp only [ix,Nat.pow_zero,Nat.pow_one,Nat.one_mul,Nat.mul_assoc] at hh <;> omega
    · have hh := Nat.mul_lt_mul_of_pos_right a (show 0<n by omega)
      rcases xi with ⟨ix,ex⟩|⟨ix,ex⟩ <;>
        simp only [ix,Nat.pow_zero,Nat.pow_one,Nat.add_mul,Nat.zero_mul,Nat.one_mul,Nat.mul_assoc] at hh <;> omega
  refine ⟨⟨ez,ec,?_,?_⟩,iz,by rw [par]; exact de⟩
  · rcases inf with b|b
    · exact Nat.le_trans (Nat.mul_le_mul_right n b) se.1
    have hh := Nat.mul_le_mul_right n b
    rcases xi with ⟨ix,ex⟩|⟨ix,ex⟩ <;>
      simp only [ix,Nat.pow_zero,Nat.pow_one,Nat.add_mul,Nat.zero_mul,Nat.one_mul,Nat.mul_assoc] at hh <;> omega
  · rcases sup with b|b
    · exact Nat.le_trans se.2 (Nat.mul_le_mul_right n b)
    have hh := Nat.mul_le_mul_right n b
    rcases xi with ⟨ix,ex⟩|⟨ix,ex⟩ <;>
      simp only [ix,Nat.pow_zero,Nat.pow_one,Nat.one_mul,Nat.mul_assoc] at hh <;> omega

def Letras : Nat → Nat → Nat → Prop
  | 0,_,_ => True
  | k+1,x,y => izquierda[21-k]?=some (x%2) ∧ derecha[21-k]?=some (y%2) ∧ Letras k (T x) (T y)

def Primera (x y h : Nat) := ∀ i < h, iterar i x ≠ iterar i y

theorem finalDesde {w : Fila} {n x y p q h : Nat} (hn : 500 ≤ n)
    (e : Estado w n x y p q) (l : Llega n x y p q h) (b : Primera x y h) :
    (h ≤ 22 → Ubicado h w n x ∧ Letras h x y) ∧
    (22 ≤ h → Letras 22 (iterar (h-22) x) (iterar (h-22) y)) := by
  induction h generalizing w x y p q with
  | zero =>
    have f := e.2.1
    simp only [Llega,peso,iterar,Nat.add_zero] at l
    unfold Figura at f
    have j : w.z=1 := by split at f <;> omega
    simp [j] at f
    have c : w.c=0 := by omega
    have unica : vivas.all (fun a => a.c != 0 || contiene (objetivo 0) a.z a.c a.r) := by decide +kernel
    have u := List.all_eq_true.mp unica w e.1
    simp only [Bool.or_eq_true,bne_iff_ne,contiene, Bool.and_eq_true,beq_iff_eq, decide_eq_true_eq] at u
    rcases u with uc|⟨⟨⟨a,d⟩,r⟩,s⟩
    · omega
    exact ⟨fun _ => ⟨⟨a.symm,d.symm,Nat.le_trans (Nat.mul_le_mul_right n r) e.2.2.1,
        Nat.le_trans e.2.2.2 (Nat.mul_le_mul_right n s)⟩,trivial⟩, by omega⟩
  | succ h ih =>
    obtain ⟨v,vv,j,d,hc,par⟩ := siguiente hn e l (b 0 (by omega))
    have sig := ih vv (avanza l) (fun i hi => b (i+1) (by omega))
    have fin : h+1 ≤ 22 → Ubicado (h+1) w n x ∧ Letras (h+1) x y := by
      intro he
      have t := sig.1 (by omega)
      have r := retro hn (by omega) e j d hc par t.1
      exact ⟨r.1,r.2.1,r.2.2,t.2⟩
    refine ⟨fin,?_⟩
    intro he
    by_cases j : h+1=22
    · have r := (fin (by omega)).2
      rw [j] at r ⊢
      exact r
    rw [show h+1-22=h-22+1 by omega,iterar,iterar]
    exact sig.2 (by omega)

theorem ultimas {n h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h) (b : Primera n (n+1) h) :
    22 ≤ h ∧ Letras 22 (iterar (h-22) n) (iterar (h-22) (n+1)) := by
  have g : 500 ≤ n := grande hn (h:=h) ⟨fun i hi => by
    have z := l.1 i hi
    unfold Marco at z
    omega,l.2.1⟩
  have e : Estado ⟨1,1,(500,1063)⟩ n n (n+1) 0 0 := by
    refine ⟨?_,by simp [Figura],by simp [Dentro]; omega⟩
    simp [vivas]
  have r := finalDesde g e l b
  have j := (entradaUnica hn l).1
  have h22 : 22 ≤ h := by
    by_cases a : h=21
    · have c := (r.1 (by omega)).1.2.1
      rw [a] at c
      contradiction
    · omega
  exact ⟨h22,r.2 h22⟩

#print axioms ultimas
end Franjas
