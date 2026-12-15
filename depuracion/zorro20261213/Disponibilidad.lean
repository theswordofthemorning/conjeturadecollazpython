/- Visitas en cualquier nivel de una salida larga. El reloj de los
   candidatos difíciles vuelve siempre al mismo corte, el 28. -/
import CorteExacto
import RigidezAncla
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

theorem margenCorto {w k : Nat} (a : 11≤w) (b : w≤k+7) (c : k≤7) :
    8*3^w ≤ 5*2^(16+k) := by
  have d : 8*3^w≤5*2^(16+(w-7)) := by
    have z : w=11 ∨ w=12 ∨ w=13 ∨ w=14 := by omega
    rcases z with rfl|rfl|rfl|rfl <;> decide
  exact Nat.le_trans d (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) (by omega)))

theorem cortoListo {n k z : Nat} (hn : 55≤n) (k7 : k≤7) (hz : 2≤z)
    (lo : 11≤peso 16 n) (b : peso 16 n≤k+7) (x : iterar 16 n+1=2^k*z) :
    Listo n (16+k) (peso 16 n+2) (z-1) := by
  have a := margenCorto lo b k7
  have c := (errorPares 16 n).1
  rw [x,←Nat.mul_assoc,←Nat.pow_add] at c
  have l := Nat.pow_le_pow_right (n:=2) (by decide) (show 16-peso 16 n≤5 by omega)
  have u := Nat.le_trans c (Nat.mul_le_mul_left _ (Nat.add_le_add_left l n))
  have v := Nat.mul_le_mul_left 8 u
  rw [←Nat.mul_assoc 8 (3^_), Nat.mul_left_comm 8 (2^_)] at v
  have t := Nat.le_trans v (Nat.mul_le_mul_right _ a)
  rw [Nat.mul_assoc, Nat.mul_left_comm 5] at t
  have d := Nat.le_of_mul_le_mul_left t (Nat.two_pow_pos _)
  refine ⟨z-1,0,by omega,by omega,?_⟩
  unfold Alcanza
  rw [iterar,peso,Nat.sub_zero,Nat.pow_zero,Nat.one_mul,Nat.pow_add 3]
  exact ⟨rfl,by omega,by omega⟩

theorem arrastrar {n h p b a : Nat} (hb : 0<b)
    (r : Listo n h p (2^a*b-1)) :
    Listo n (h+a) (p+a) (3^a*b-1) := by
  have u := Nat.mul_pos (Nat.two_pow_pos a) hb
  have e : 2^a*b-1+1=2^a*b := by omega
  have g := unos e
  have l := sigueListo r a
  rwa [pesoUnos (show 2^a ∣ 2^a*b-1+1 from ⟨_,e⟩),
      show iterar a (2^a*b-1)=3^a*b-1 by omega] at l

theorem facil {n s q L : Nat} (hn : 55≤n) (lo : 11≤peso 16 n)
    (x : iterar 16 n+1=2^s*q) (hq : 0<q) (hl : 1≤L) (b : L≤s)
    (f : 8≤s-L ∨ peso 16 n≤s-L+7) :
    Listo n (16+s) (peso 16 n+2+L) (3^L*q-1) := by
  let k := s-L
  have d : s=k+L := by unfold k; omega
  have e := Nat.mul_le_mul_right q (Nat.pow_le_pow_right (n:=2) (by decide) hl)
  have z : 2≤2^L*q := by omega
  rw [d,Nat.pow_add,Nat.mul_assoc] at x
  rw [d,←Nat.add_assoc]
  apply arrastrar hq
  by_cases t : 8≤k
  · exact disponible (by omega) t z x
  · exact cortoListo hn (by omega) z lo (by unfold k at *; omega) x

-- R = L-(s-12). La entrada fijada en el corte 28 usa X/4096.
def admite28 (n R : Nat) : Prop :=
  (5≤R ∧ 22≤peso 16 n+2+R) →
    Listo n 28 (peso 16 n+2+R) (3^R*((iterar 16 n+1)/4096)-1)

theorem comprime {n s q L : Nat} (lo : 11≤peso 16 n)
    (x : iterar 16 n+1=2^s*q) (hq : 0<q) (hs : 17≤s) (hl : 1≤L) :
    Listo n (16+s) (peso 16 n+2+L) (3^L*q-1) ↔ admite28 n (L-(s-12)) := by
  let a := s-12
  let R := L-a
  have ha : s=12+a := by unfold a; omega
  have hn : 55≤n := by
    have u := techo 16 n
    rw [x] at u
    have g := Nat.mul_le_mul_right q (Nat.pow_le_pow_right (n:=2) (by decide) hs)
    omega
  unfold admite28
  change _ ↔ (5≤R ∧ 22≤peso 16 n+2+R) → Listo n 28 (peso 16 n+2+R)
    (3^R*((iterar 16 n+1)/4096)-1)
  by_cases h : 5≤R ∧ 22≤peso 16 n+2+R
  · have eq : L=R+a := by unfold R at *; omega
    let b := 3^R*q
    have p : 0<b := Nat.mul_pos (Nat.pow_pos (by decide)) hq
    have d : 243 ∣ b := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 h.1) q
    have e : 3^R*((iterar 16 n+1)/4096)=2^a*b := by
      rw [x,ha,Nat.pow_add,Nat.mul_assoc,show 4096=2^12 by decide,
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      unfold b
      ac_rfl
    rw [e,show 16+s=28+a by omega,eq,←Nat.add_assoc (peso 16 n+2),
        Nat.pow_add 3 R,show 3^R*3^a*q=3^a*b by unfold b; ac_rfl]
    constructor
    · rintro ⟨m,j,hm,ml,al⟩ _
      obtain ⟨i,_,l⟩ := ancla h.2 d p al
      exact ⟨m,i,hm,ml,l⟩
    · exact fun r => arrastrar p (r h)
  · have r : L≤s ∧ (8≤s-L ∨ peso 16 n≤s-L+7) := by
      unfold R at *
      omega
    exact ⟨fun _ g => (h g).elim,fun _ => facil hn lo x hq hl r.1 r.2⟩

#print axioms margenCorto
#print axioms cortoListo
#print axioms arrastrar
#print axioms facil
#print axioms comprime
end RamaImpar
