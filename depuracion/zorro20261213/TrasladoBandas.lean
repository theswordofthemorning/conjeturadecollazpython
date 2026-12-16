/- Transportar todos los enteros pequeños a índices de la banda,
   conservando el color y con una etiqueta de ocho valores. -/
import SemillasBanda

namespace IndiceOnce.Traslado
open Salidas Copa Semillas
set_option maxHeartbeats 1800000

def Puente (n x t : Nat) :=
  (t=0 ∧ x=n) ∨
  (t=1 ∧ ∃ k a, a%2=1 ∧ n=2^k*a ∧ x=2^k*(4*a+1))

theorem parte (n : Nat) (p : 0<n) : ∃ k a, a%2=1 ∧ n=2^k*a := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · obtain ⟨k,a,o,e⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨k+1,a,o,by rw [Nat.pow_succ',Nat.mul_assoc,←e]; omega⟩
    exact ⟨0,n,h,by simp⟩

theorem guarda {n : Nat} (p : 0<n) :
    ∃ x t, Puente n x t ∧ 0<x ∧ x≤5*n ∧ x%3≠0 ∧ (Llega n ↔ Llega x) := by
  by_cases g : n%3=0
  · obtain ⟨k,a,o,e⟩ := parte n p
    have pos := Nat.two_pow_pos k
    have nd : (2^k)%3≠0 := by
      have b : Nat.Coprime 3 (2^k) := (by decide : Nat.Coprime 3 2).pow_right _
      intro h
      have := b.dvd_of_dvd_mul_left
        (show 3 ∣ 2^k*1 by simpa using Nat.dvd_of_mod_eq_zero h)
      omega
    have eq : 2^k*(4*a+1)=4*n+2^k := by rw [e]; grind
    have nz : 2^k≤n := by
      rw [e]
      simpa using Nat.mul_le_mul_left (2^k) (show 1≤a by omega)
    have h : Previa ((3*a+1)/2) a := ⟨o,0,by omega⟩
    have r := (igual h).trans (igual (crece h)).symm
    have u := avanza (2^k*a) k
    have v := avanza (2^k*(4*a+1)) k
    rw [dobles] at u v
    exact ⟨_,1,Or.inr ⟨rfl,k,a,o,e,rfl⟩,by omega,by omega,by omega,
      by rw [e,←u,←v]; exact r⟩
  exact ⟨n,0,Or.inl ⟨rfl,rfl⟩,p,by omega,g,Iff.rfl⟩

theorem exponente {k l a b : Nat} (p : a%2=1) (h : 2^k*a=2^l*b) : l≤k := by
  apply Nat.le_of_not_gt
  intro h1
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show k+1≤l by omega)
  rw [e,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at h
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h
  omega

theorem recupera {n m x t : Nat} (p : Puente n x t) (q : Puente m x t) : n=m := by
  rcases p with ⟨h,e⟩|⟨h,k,a,o,e,u⟩ <;>
    rcases q with ⟨j,f⟩|⟨j,l,b,w,f,v⟩ <;> try omega
  have z := u.symm.trans v
  have := exponente (by omega) z
  have := exponente (by omega) z.symm
  rw [show k=l by omega] at z e
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) z
  rw [e,f,show a=b by omega]

theorem marca {x : Nat} (p : 0<x) (g : x%3≠0) :
    ∃ y j, Apta y ∧ j<4 ∧ 3*y+1=2^(j+1)*x ∧ 3*y≤16*x ∧ (Llega x ↔ Llega y) := by
  suffices ∃ y j, Apta y ∧ j<4 ∧ 3*y+1=2^(j+1)*x ∧ 3*y≤16*x by
    obtain ⟨y,j,r,h,e,q⟩ := this
    exact ⟨y,j,r,h,e,q,(igual (show Previa x y from ⟨r.2.1,j,e⟩)).symm⟩
  rcases (show x%9=1 ∨ x%9=2 ∨ x%9=4 ∨ x%9=5 ∨ x%9=7 ∨ x%9=8 by omega)
    with h|h|h|h|h|h
  · exact ⟨(4*x-1)/3,1,by unfold Apta; omega,by decide,by omega,by omega⟩
  · exact ⟨(2*x-1)/3,0,by unfold Apta; omega,by decide,by omega,by omega⟩
  · exact ⟨(4*x-1)/3,1,by unfold Apta; omega,by decide,by omega,by omega⟩
  · exact ⟨(8*x-1)/3,2,by unfold Apta; omega,by decide,by omega,by omega⟩
  · exact ⟨(16*x-1)/3,3,by unfold Apta; omega,by decide,by omega,by omega⟩
  · exact ⟨(2*x-1)/3,0,by unfold Apta; omega,by decide,by omega,by omega⟩

def Enlace (n b i : Nat) :=
  ∃ x t y j, Puente n x t ∧ Apta y ∧ Previa y (2*b-1) ∧
    j<4 ∧ 3*y+1=2^(j+1)*x ∧ i=4*t+j

theorem banda {n Y : Nat} (p : 0<n) (l : n≤Y) :
    ∃ b i, 36*Y≤b ∧ b<144*Y ∧ i<8 ∧ Enlace n b i ∧ (Llega n ↔ Llega (2*b-1)) := by
  obtain ⟨x,t,a,h,u,v,w⟩ := guarda p
  obtain ⟨y,j,r,s,e,g,k⟩ := marca h v
  obtain ⟨b,f,d,z⟩ := situar (X:=36*Y) r (by omega)
  have : t≤1 := by rcases a with q|q <;> omega
  exact ⟨b,4*t+j,f,by omega,by omega,⟨x,t,y,j,a,r,z,s,e,rfl⟩,
    (w.trans k).trans (igual z).symm⟩

theorem carga {n m b i : Nat} (a : Enlace n b i) (d : Enlace m b i) : n=m := by
  obtain ⟨x,t,y,j,p,g,h,l,e,u⟩ := a
  obtain ⟨z,s,w,k,q,f,c,r,v,o⟩ := d
  have := unico g f h c
  rw [←this,show k=j by omega,e] at v
  rw [←Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) v,show s=t by omega] at q
  exact recupera p q

#print axioms guarda
#print axioms recupera
#print axioms marca
#print axioms banda
#print axioms carga
end IndiceOnce.Traslado
