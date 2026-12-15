/- Los cinco niveles altos se cotejan en el corte inicial después de
   deshacer las últimas doce entradas del visitante. -/
import BarreraSalida
import AltosCortes
namespace RamaImpar.Altos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2800000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem coste {h p j m : Nat} (hh : 17≤h) (hp : h≤p+1)
    (w : peso j m≤p) (c : 2^j*3^(p-peso j m)≤9*2^h) :
    3≤peso j m ∧ j≤peso j m+6 := by
  constructor
  · apply Nat.le_of_not_gt
    intro no
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hh
    have e := Nat.pow_le_pow_right (n:=3) (by decide) (show 14+k≤p-peso j m by omega)
    have t := Nat.le_mul_of_pos_left (3^(p-peso j m)) (Nat.two_pow_pos j)
    have g := Nat.pow_le_pow_left (by decide : 2≤3) k
    have z := Nat.two_pow_pos k
    rw [Nat.pow_add] at e
    rw [Nat.pow_add 2 17 k] at c
    omega
  · have d := Nat.pow_le_pow_left (by decide : 2≤3) (p-peso j m)
    have t := Nat.le_trans (Nat.mul_le_mul_left _ d) c
    rw [←Nat.pow_add] at t
    apply Nat.le_of_not_gt
    intro no
    have z := Nat.pow_le_pow_right (n:=2) (by decide) (show h+4≤j+(p-peso j m) by omega)
    rw [Nat.pow_add] at z
    have := Nat.two_pow_pos h
    omega

theorem bajar {p a b m j : Nat} (hp : 15≤p) (d : 9 ∣ b) (pos : 0<b)
    (al : Alcanza (16+a) (p+a) (3^a*b-1) m j) :
    ∃ i, Alcanza 16 p (2^a*b-1) m i := by
  induction a generalizing b j with
  | zero => exact ⟨j,by simpa using al⟩
  | succ a ih =>
    obtain ⟨l,w,c⟩ := al
    have t := coste (by omega : 17≤16+(a+1)) (by omega : 16+(a+1)≤p+(a+1)+1) w c
    have r : iterar j m%27=26 := by
      have f := Nat.mul_pos (Nat.pow_pos (n:=a+1) (by decide : 0<3)) pos
      obtain ⟨u,hu⟩ := d
      rw [hu,Nat.pow_succ',show 3*3^a*(9*u)=27*(3^a*u) by
         rw [show (27:Nat)=3*9 by decide]; ac_rfl] at l f
      omega
    obtain ⟨i,rfl,k,v⟩ := ultimoForzado r t.1 t.2
    have f := Nat.mul_pos (Nat.pow_pos (n:=a) (by decide : 0<3)) pos
    rw [Nat.pow_succ',Nat.mul_assoc] at l
    rw [k,←Nat.add_assoc p a 1,Nat.add_sub_add_right,Nat.pow_succ',
        Nat.mul_assoc,←Nat.add_assoc 16 a 1,Nat.pow_succ _ (16+a)] at c
    have z : iterar i m=3^a*(2*b)-1 := by
      rw [show 3^a*(2*b)=2*(3^a*b) by ac_rfl]
      omega
    have u := ih (Nat.dvd_mul_left_of_dvd d _) (by omega : 0<2*b)
        (show Alcanza (16+a) (p+a) (3^a*(2*b)-1) m i from ⟨z,by omega,by omega⟩)
    rwa [Nat.pow_succ 2 a,Nat.mul_assoc (2^a)]

theorem sinMayor {n i m j : Nat} (v : altos (n%589824)=true) (hi : i<5)
    (al : Alcanza 16 (peso 16 n+2+(2+i)) (3^(2+i)*(iterar 16 n+1)-1) m j) :
    False := by
  let r := n%589824
  let t := n/589824
  have a := alzarNueve 16 r t
  rw [show r+9*2^16*t=n by exact Nat.mod_add_div _ _] at a
  simp only [altos,List.all_eq_true,List.mem_range] at v
  have g := v i hi
  have p := Nat.pow_pos (n:=2+i) (by decide : 0<3)
  have l : 3^(2+i)*(iterar 16 n+1)-1 =
      3^(2+i)*(iterar 16 r+1)-1+3^(peso 16 r+2+(2+i))*t := by
    rw [a.1,show iterar 16 r+3^(peso 16 r+2)*t+1=iterar 16 r+1+3^(peso 16 r+2)*t by omega,
        Nat.mul_add _ (iterar 16 r+1),Nat.pow_add 3 (peso 16 r+2),
        show 3^(2+i)*(3^(peso 16 r+2)*t)=3^(peso 16 r+2)*3^(2+i)*t by ac_rfl]
    have u : 0<3^(2+i)*(iterar 16 r+1) := Nat.mul_pos p (by omega)
    omega
  rw [a.2,l] at al
  exact (leer g al).1 rfl

theorem siete {n : Nat} (v : altos (n%589824)=true)
    (p : n%589824 ∈ QuinceMenos.pendientes) (d : 2^12 ∣ iterar 16 n+1) :
    SinAltos n := by
  have l := pesoPendiente p
  obtain ⟨q,t⟩ := d
  have eq : (iterar 16 n+1)/4096=q := by omega
  have hq : 0<q := by omega
  intro R hr he y
  obtain ⟨m,j,_,ml,b⟩ := y ⟨by omega,by omega⟩
  rw [eq] at b
  by_cases a : R≤13
  · have f := cerradaRatón (s:=10) p ⟨q,t⟩
    have e := unos t
    rw [←Salidas.sumar] at e
    have z : peso 28 n+2=peso 16 n+2+12 := by
      change peso (16+12) n+2=_
      rw [sumaPesos,pesoUnos (show 2^12 ∣ iterar 16 n+1 from ⟨q,t⟩)]
    change Cerrada n 28 (peso 28 n+2) (iterar 28 n) at f
    change iterar 28 n+1=3^12*q at e
    rw [z] at f
    rcases (show R=12 ∨ R=13 by omega) with rfl|rfl
    · rw [show 3^12*q-1=iterar 28 n by omega] at b
      have := (f.1 m j b).1
      omega
    · rw [show 3^13*q-1=3*iterar 28 n+2 by omega,
          show peso 16 n+2+13=peso 16 n+2+12+1 by omega] at b
      exact f.2 m j b
  · let i := R-14
    have ri : R=12+(2+i) := by unfold i; omega
    have div : 9 ∣ 3^(2+i)*q :=
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (show 2≤2+i by omega)) q
    rw [ri,show peso 16 n+2+(12+(2+i))=peso 16 n+2+(2+i)+12 by omega,
        Nat.pow_add 3 12,Nat.mul_assoc] at b
    obtain ⟨k,u⟩ := bajar (a:=12) (p:=peso 16 n+2+(2+i)) (by omega) div
      (Nat.mul_pos (Nat.pow_pos (by decide)) hq) b
    rw [show 2^12*(3^(2+i)*q)=3^(2+i)*(iterar 16 n+1) by rw [t]; ac_rfl] at u
    exact sinMayor v (by omega : i<5) u

#print axioms bajar
#print axioms sinMayor
#print axioms siete
end RamaImpar.Altos
