import CuentaPares
import IntervaloImpar

/-! Tras la apertura de dos impares, sólo quedan sesenta diferencias
enteras posibles con U=(16n-7)/9. -/
namespace DesplazaCuatro
open Salidas Reinicios FechaImpar CuatroImpares CuentaPares
open IdentidadBase

variable {t h u j : Nat}

def U (t : Nat) := 377569 + 1048576*t

theorem menor (x i : Nat) :
    3^peso i x * (x+1) ≤ 2^i * (iterar i x+1) := by
  induction i with
  | zero => simp [peso,iterar]
  | succ i ih =>
    have g : 3^(iterar i x%2)*(iterar i x+1)≤2*(T (iterar i x)+1) := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one (iterar i x) with e|e <;>
        simp [e] <;> omega
    rw [ultimo,peso_ultimo,Nat.pow_add,Nat.pow_succ,
        Nat.mul_comm (3^peso i x),Nat.mul_assoc,Nat.mul_assoc (2^i)]
    calc
      _ ≤ 3^(iterar i x%2) * (2^i * (iterar i x+1)) := Nat.mul_le_mul_left _ ih
      _ = 2^i * (3^(iterar i x%2)*(iterar i x+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ g

theorem dieciseis (t : Nat) :
    peso 16 (n t)=11 ∧ Cuenta 1 origen (n t) 16 := by
  have w : peso 16 (n t)=11 := by
    have u : n t=212383+2^16*(9*t) := by unfold n; omega
    rw [u,(alzar 16 _ _).2]
    decide +kernel
  refine ⟨w,?_⟩
  unfold Cuenta
  rw [w,entrada,show origen (16-11)=631 by decide +kernel]
  unfold X n
  omega

theorem cerca (ini : 16≤h) (fin : h≤116) (libre : ¬ Llega (n t) h 2)
    (eq : iterar (h+4) u=iterar h (n t))
    (pe : peso (h+4) u=peso h (n t)+2) (su : Alto (n t) (h+4) u) :
    U t≤u+30 ∧ u≤U t+29 := by
  have hn : 212383≤n t := by unfold n; omega
  have ph := Nat.le_trans (cota_peso h (n t)) fin
  have talla : 100*(peso h (n t)+1)≤n t := by omega
  have sn : Alto (n t) h (n t) := alto (by omega) libre rfl (by omega)
  obtain ⟨wo,co⟩ := dieciseis t
  have en := extender cotas.1 fin (by omega) co
    (fun i hi => piso talla sn sn rfl (by simp) (by simp) hi) ini
  have ph' : 3^peso (h+4) u=9*3^peso h (n t) := by
    rw [pe,Nat.pow_add,Nat.mul_comm]
  have hb : 2^(h+4)=16*2^h := by rw [Nat.pow_add,Nat.mul_comm]
  have eu := extender cotas.2.1 (show h+4≤120 by omega) (s:=0) (by omega)
    (by simp [Cuenta,iterar,peso]) (fun i hi => piso talla sn su eq ph' hb hi) (by omega)
  have fn : origen (h-peso h (n t))≤15951 :=
    (of_decide_eq_true (List.all_eq_true.mp cotas.2.2 (h-peso h (n t))
      (List.mem_range.mpr (by omega)))).1
  have fu : rival (h+4-peso (h+4) u)≤292384 :=
    (of_decide_eq_true (List.all_eq_true.mp cotas.2.2 (h+4-peso (h+4) u)
      (List.mem_range.mpr (by omega)))).2
  have mn := menor (n t) h
  have mu := menor u (h+4)
  unfold Cuenta at en eu
  rw [ph',hb,eq] at eu mu
  have g : 0<3^peso h (n t) := Nat.pow_pos (by decide)
  have upper : 9000*(u+1)≤16*(1000*(n t+1)+origen (h-peso h (n t))) := by
    apply Nat.le_of_mul_le_mul_left _ g
    calc
      _ = 1000*(9*3^peso h (n t)*(u+1)) := by rw [show 9000=1000*9 by decide]; ac_rfl
      _ ≤ 1000*(16*2^h*(iterar h (n t)+1)) := Nat.mul_le_mul_left _ mu
      _ = 16*(1000*1*2^h*(iterar h (n t)+1)) := by ac_rfl
      _ ≤ 16*(3^peso h (n t)*(1000*1*(n t+1)+origen (h-peso h (n t)))) :=
        Nat.mul_le_mul_left _ en
      _ = _ := by rw [Nat.mul_one]; ac_rfl
  have lower : 16000*(n t+1)≤9000*(u+1)+rival (h+4-peso (h+4) u) := by
    apply Nat.le_of_mul_le_mul_left _ g
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<9)
    calc
      _ = 1000*9*16*(3^peso h (n t)*(n t+1)) := by rw [show 16000=1000*16 by decide]; ac_rfl
      _ ≤ 1000*9*16*(2^h*(iterar h (n t)+1)) := Nat.mul_le_mul_left _ mn
      _ = 1000*9*(16*2^h)*(iterar h (n t)+1) := by ac_rfl
      _ ≤ 9*3^peso h (n t)*(1000*9*(u+1)+rival (h+4-peso (h+4) u)) := eu
      _ = _ := by rw [Nat.mul_assoc 9]
  unfold U
  unfold n at *
  omega


def previo (k : Nat) : Bool :=
  let v := 377539+k
  decide (k%9=3) || (List.range 21).any fun i =>
    decide (iterar i v < 212383 ∧ 3^peso i v*2^(20-i) ≤ 589824)

theorem sesenta : (List.range 60).all previo=true := by decide +kernel

theorem resto (li : 16≤h) (su : Alto (n t) (h+4) u)
    (r : (u+1)%9=0) (c : U t≤u+30 ∧ u≤U t+29) : t%9=4 := by
  unfold U at c
  let k := u+30-(377569+1048576*t)
  have hk : k<60 := by unfold k; omega
  have e : u=377539+k+2^20*t := by unfold k; omega
  have vale := List.all_eq_true.mp sesenta k (List.mem_range.mpr hk)
  simp only [previo,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range] at vale
  rcases vale with v | ⟨i,hi,menor,coef⟩
  · omega
  have g := su i (by omega)
  rw [e,show 2^20=2^i*2^(20-i) by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)],
      Nat.mul_assoc (2^i), (alzar i _ _).1, ← Nat.mul_assoc] at g
  have a := Nat.mul_le_mul_right t coef
  unfold n at g
  omega

open IntervaloImpar

theorem hasta16 (c : h≤16) (ok : Llega (n t) h 4) : t%9=4 := by
  have v : piso 212383 16 4 ⟨9,4,4⟩=true := by decide +kernel
  obtain ⟨m,j,_,mn,eq,pe⟩ := ok
  obtain ⟨j',e,p⟩ := prolongar eq c
  have g : peso j' m ≤ peso 16 (n t)+4 := by omega
  have r := (necesario (t:=t) v mn e g).2
  exact r.elim id id

theorem identidad (r : t%9=4) : Llega (n t) h 4 := by
  have v : testigo 212383 0 4 9 4 6 2031943=true := by decide +kernel
  obtain ⟨m,j,pos,mn,eq,pe⟩ := suficiente v r
  obtain ⟨j',e,p⟩ := prolongar eq (Nat.zero_le h)
  exact ⟨m,j',pos,mn,e,by unfold n; unfold M at *; omega⟩

theorem ciento_dieciseis (t h : Nat) (fin : h≤116) :
    Llega (n t) h 4 ↔ Llega (n t) h 2 ∨ t%9=4 := by
  constructor
  · intro hay
    by_cases otra : Llega (n t) h 2
    · exact Or.inl otra
    right
    by_cases inicial : h≤16
    · exact hasta16 inicial hay
    have ini : 16≤h := by omega
    have hn : 212383≤n t := by unfold n; omega
    obtain ⟨m,j,pm,mn,e,p⟩ := hay
    have ph := Nat.le_trans (cota_peso h (n t)) fin
    obtain ⟨u,_,r,eq,pe,su⟩ := apertura (by omega) otra pm mn e p
    exact resto ini su r (cerca ini fin otra eq pe su)
  rintro (⟨m,j,pos,mn,e,p⟩ | r)
  · exact ⟨m,j,pos,mn,e,by omega⟩
  exact identidad r

end DesplazaCuatro
#print axioms DesplazaCuatro.cerca
#print axioms DesplazaCuatro.sesenta
#print axioms DesplazaCuatro.ciento_dieciseis
