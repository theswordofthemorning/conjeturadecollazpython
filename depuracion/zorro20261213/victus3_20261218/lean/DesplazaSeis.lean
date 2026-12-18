import DesplazaCuatro

/-! Se elige la última entrada menor del visitante. La continuación
tiene coste cuatro o cinco sobre el origen cuando ya se excluyó R⁴.
La escala obliga al coste cinco y determina el reloj. -/
namespace DesplazaSeis
open Salidas Reinicios FechaImpar CuatroImpares CuentaPares
set_option maxHeartbeats 10000000

variable {n h m j i u : Nat}

theorem ultimo_menor (pos : 0<m) (menor : m<n)
    (eq : iterar j m=iterar h n) (pe : peso j m≤peso h n+6) (an : Alto n h n) :
    ∃ s l, 0<s ∧ s<n ∧ s%2=1 ∧ 2*T s=3*s+1 ∧ Alto n l (T s) ∧
      iterar l (T s)=iterar h n ∧ peso l (T s)≤peso h n+5 := by
  induction j using Nat.strongRecOn generalizing m with
  | ind j ih =>
    cases j with
    | zero =>
      have a : n≤iterar h n := an h (Nat.le_refl _)
      rw [iterar] at eq
      omega
    | succ j =>
      rw [iterar] at eq
      rw [peso] at pe
      by_cases b : Alto n j (T m)
      · have a : n≤T m := b 0 (by omega)
        have e : m%2=1 := by
          rcases Nat.mod_two_eq_zero_or_one m with z|z
          · unfold T at a
            rw [if_pos z] at a
            omega
          exact z
        have e' : 2*T m=3*m+1 := by unfold T; rw [if_neg (by omega)]; omega
        exact ⟨m,j,pos,menor,e,e',b,eq,by omega⟩
      have ex : ∃ i, i≤j ∧ iterar i (T m)<n := by
        apply Classical.byContradiction
        intro r
        apply b
        intro i hi
        by_cases c : n≤iterar i (T m)
        · exact c
        exact False.elim (r ⟨i,hi,by omega⟩)
      obtain ⟨i,ij,c⟩ := ex
      have pp : 0<T m := Precio.positivo (i:=1) pos
      apply ih (j-i) (by omega) (Precio.positivo pp) c
      · rw [← sumar,Nat.add_sub_of_le ij,eq]
      rw [← Nat.add_sub_of_le ij,junta] at pe
      omega

theorem reloj (hn : 100*(peso h n+6)≤n) (an : Alto n h n) (au : Alto n j u)
    (e : iterar j u=iterar h n) (p : peso j u≤peso h n+5)
    (q : peso h n+4≤peso j u) (sm : 2*u≤3*n) :
    peso j u=peso h n+5 ∧ j=h+8 := by
  have lo : n≤u := au 0 (by omega)
  have ba := superior an (by omega)
  have bu := superior au (by omega)
  have ia := Precio.inferior h n
  have iu := Precio.inferior j u
  rw [e] at bu iu
  have pos : 0<3^peso h n := Nat.pow_pos (by decide)
  have l (k : Nat) (kj : j≤h+k) :
      3^peso j u * u ≤ 3^peso h n * (2^k * (n+peso h n)) := by
    have a := Nat.mul_le_mul_right (iterar h n) (Nat.pow_le_pow_right (by decide : 0<2) kj)
    rw [Nat.pow_add,Nat.mul_right_comm] at a
    have d := Nat.le_trans iu (Nat.le_trans a (Nat.mul_le_mul_right _ ba))
    rw [Nat.mul_assoc,Nat.mul_comm (n+_)] at d
    exact d
  have r (k : Nat) (kj : h+k≤j) :
      3^peso h n * (2^k*n) ≤ 3^peso j u * (u+peso j u) := by
    have a := Nat.mul_le_mul_right (iterar h n) (Nat.pow_le_pow_right (by decide : 0<2) kj)
    rw [Nat.pow_add,Nat.mul_right_comm] at a
    have d := Nat.le_trans (Nat.mul_le_mul_right _ ia) (Nat.le_trans a bu)
    rw [Nat.mul_assoc,Nat.mul_comm n] at d
    exact d
  by_cases a : peso j u=peso h n+4
  · by_cases b : j≤h+6
    · have d := l 6 b
      rw [a,Nat.pow_add,Nat.mul_assoc] at d
      have := Nat.le_of_mul_le_mul_left d pos
      omega
    have d := r 7 (by omega)
    rw [a,Nat.pow_add,Nat.mul_assoc] at d
    have := Nat.le_of_mul_le_mul_left d pos
    omega
  have a' : peso j u=peso h n+5 := by omega
  refine ⟨a',?_⟩
  by_cases b : j≤h+7
  · have d := l 7 b
    rw [a',Nat.pow_add,Nat.mul_assoc] at d
    have := Nat.le_of_mul_le_mul_left d pos
    omega
  by_cases c : h+9≤j
  · have d := r 9 c
    rw [a',Nat.pow_add,Nat.mul_assoc] at d
    have := Nat.le_of_mul_le_mul_left d pos
    omega
  omega

theorem apertura (hn : 100*(peso h n+6)≤n)
    (libre : ¬ Llega n h 4) (hay : Llega n h 6) :
    ∃ s, 0<s ∧ s<n ∧ s%2=1 ∧ 2*T s=3*s+1 ∧ Alto n (h+8) (T s) ∧
      iterar (h+8) (T s)=iterar h n ∧ peso (h+8) (T s)=peso h n+5 := by
  have an : Alto n h n := by
    apply alto (by omega) _ rfl (by omega)
    rintro ⟨x,l,px,mx,eq,pe⟩
    exact libre ⟨x,l,px,mx,eq,by omega⟩
  obtain ⟨x,j,pos,mn,eq,pe⟩ := hay
  obtain ⟨s,l,ps,ms,es,fs,su,f,p⟩ := ultimo_menor pos mn eq pe an
  have q : peso h n+4≤peso l (T s) := by
    by_cases c : peso l (T s)<peso h n+4
    · exact False.elim (libre ⟨s,l+1,ps,ms,f,by rw [peso]; omega⟩)
    omega
  obtain ⟨w,rfl⟩ := reloj hn an su f p q (by omega)
  exact ⟨_,ps,ms,es,fs,su,f,w⟩
end DesplazaSeis

namespace DesplazaSeis
open Salidas Reinicios FechaImpar CuatroImpares CuentaPares
open DesplazaCuatro

def f (e : Nat) := 505*e
def g (e : Nat) := 129280*e

theorem cotas :
    dentro 1 1 45 0 f=true ∧ dentro 243 256 53 0 g=true ∧
    (List.range 46).all (fun i => (List.range (i+1)).all (fun v =>
      decide (100*1*2^i≤101*1*3^v → i-v≤16)))=true := by decide +kernel

variable {n h u m : Nat}

theorem cerca (fin : h≤45) (talla : 100*(peso h n+1)≤n) (sn : Alto n h n)
    (eq : iterar (h+8) u=iterar h n) (pe : peso (h+8) u=peso h n+5)
    (su : Alto n (h+8) u) (lin : 2*u=3*m+1) :
    512*n≤729*m+5200 ∧ 729*m≤512*n+4000 := by
  have ph := cota_peso h n
  have pn (i : Nat) (l : i≤h) : 100*1*2^i≤101*1*3^peso i n :=
    piso talla sn sn rfl (by simp) (by simp) l
  have en := extender cotas.1 fin (s:=0) (by omega)
    (by simp [Cuenta,iterar,peso,f]) pn (by omega)
  have ph' : 3^peso (h+8) u=243*3^peso h n := by
    rw [pe,Nat.pow_add,Nat.mul_comm]
  have hb : 2^(h+8)=256*2^h := by rw [Nat.pow_add,Nat.mul_comm]
  have eu := extender cotas.2.1 (show h+8≤53 by omega) (s:=0) (by omega)
    (by simp [Cuenta,iterar,peso,g]) (fun i hi => piso talla sn su eq ph' hb hi) (by omega)
  have d := List.all_eq_true.mp cotas.2.2 h (List.mem_range.mpr (by omega))
  have lim := of_decide_eq_true (List.all_eq_true.mp d (peso h n)
    (List.mem_range.mpr (by omega))) (pn h (Nat.le_refl _))
  have mn := menor n h
  have mu := menor u (h+8)
  unfold Cuenta at en eu
  rw [ph',hb,eq] at eu mu
  have p : 0<3^peso h n := Nat.pow_pos (by decide)
  have upper : 243000*(u+1)≤256*(1000*(n+1)+f (h-peso h n)) := by
    apply Nat.le_of_mul_le_mul_left _ p
    calc
      _ = 1000*(243*3^peso h n*(u+1)) := by rw [show 243000=1000*243 by decide]; ac_rfl
      _ ≤ 1000*(256*2^h*(iterar h n+1)) := Nat.mul_le_mul_left _ mu
      _ = 256*(1000*1*2^h*(iterar h n+1)) := by ac_rfl
      _ ≤ 256*(3^peso h n*(1000*1*(n+1)+f (h-peso h n))) :=
        Nat.mul_le_mul_left _ en
      _ = _ := by rw [Nat.mul_one]; ac_rfl
  have lower : 256000*(n+1)≤243000*(u+1)+g (h+8-peso (h+8) u) := by
    apply Nat.le_of_mul_le_mul_left _ p
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<243)
    calc
      _ = 1000*243*256*(3^peso h n*(n+1)) := by rw [show 256000=1000*256 by decide]; ac_rfl
      _ ≤ 1000*243*256*(2^h*(iterar h n+1)) := Nat.mul_le_mul_left _ mn
      _ = 1000*243*(256*2^h)*(iterar h n+1) := by ac_rfl
      _ ≤ 243*3^peso h n*(1000*243*(u+1)+g (h+8-peso (h+8) u)) := eu
      _ = _ := by rw [Nat.mul_assoc 243]
  unfold f at upper
  unfold g at lower
  omega

end DesplazaSeis
#print axioms DesplazaSeis.apertura
#print axioms DesplazaSeis.cerca
