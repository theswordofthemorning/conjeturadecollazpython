/- Un representante pendiente por altura para el salto 14 y otro descenso para toda la clase. -/
import ExponenteDoce
namespace ExponenteDoce
open Extensiones Salidas Copa TresUnos SieteRelojes PlazoRama PodaM PruebaM

theorem cotas (s : Nat) :
    10≤coste s ∧ coste s≤15 ∧ objetivo s<2^(coste s) ∧ objetivo s%2=1 := by
  unfold coste objetivo
  split <;> decide

theorem representante {s : Nat} (hs : 300≤s) :
    ∃ t, t<2^(coste s) ∧ t%2=1 ∧ ∀ j,
      Encuentro (N s (t+2^(coste s)*j)) (s+coste s) := by
  let c := 3^(188+(s-300)/2)
  have hc : c%2=1 := by unfold c; rw [Nat.pow_mod]; simp
  obtain ⟨h1,h2,h3,h4⟩ := cotas s
  obtain ⟨w,hw,he⟩ := Dirigir.hay_resto (coste s) 0 c (objetivo s) hc h3
  rw [Nat.zero_add] at he
  obtain ⟨t,ht,hq⟩ := logaritmo (m:=s) hw
  have hv (j : Nat) : FijoP.Q s (t+2^(coste s)*j)%2^(coste s)=w := by
    obtain ⟨q,h⟩ := hq j
    rw [FijoP.expansion] at h
    rw [Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h),
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw]
  have hz (j : Nat) : z s (t+2^(coste s)*j)%2^(coste s)=objetivo s := by
    unfold z
    rw [Nat.mul_mod,hv,←Nat.mod_eq_of_lt hw,←Nat.mul_mod]
    exact he
  have hd : 2 ∣ 2^(coste s) := Nat.pow_dvd_pow 2 (by omega : 1≤coste s)
  have hh := hz 0
  rw [Nat.mul_zero,Nat.add_zero] at hh
  have hm := congrArg (· % 2) hh
  rw [Nat.mod_mod_of_dvd _ hd,h4] at hm
  change c*FijoP.Q s t%2=1 at hm
  rw [Nat.mul_mod,hc,Nat.one_mul] at hm
  have hu := FijoP.fijo (k:=1) (s:=1) (by decide) t (s-1)
  rw [show 1+(s-1)=s by omega] at hu
  have := FijoP.residuo t
  have ho : t%2=1 := by omega
  refine ⟨t,ht,ho,fun j => (exacto hs ?_).2.mpr (hz j)⟩
  have := Nat.dvd_mul_right_of_dvd hd j
  omega

theorem pendiente {s t : Nat} (hs : 300≤s) (ht : t%2=1) (hu : t<2^(coste s)) :
    FaltaM (N s t) ∧ Pendiente (A (N s t)) := by
  have hh := alto hs ht
  have hv : N s t < 2^(s+coste s) := by
    have h := Nat.mul_le_mul_left (2^s) (Nat.succ_le_of_lt hu)
    have := Nat.lt_two_pow_self (n:=s)
    rw [Nat.mul_succ,←Nat.pow_add] at h
    unfold N
    omega
  have hl := (Nat.log2_lt (by omega : N s t≠0)).mpr hv
  refine ⟨(plazoM (by omega)).mpr ?_,ceros (by omega) ?_⟩
  · rintro ⟨i,j,hi,hj,he⟩
    exact (exacto hs ht).1 ⟨i,j,by omega,by omega,he⟩
  have hd : 2^2 ∣ 2^s*t := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _
  unfold N
  omega

theorem uno (r : Nat) :
    let s := 364+512*r
    FaltaM (N s 1) ∧ Pendiente (A (N s 1)) ∧
      ¬ Encuentro (N s 1) (s+9) ∧ Encuentro (N s 1) (s+10) := by
  let s := 364+512*r
  have hs : 300≤s := by unfold s; omega
  have he : coste s=10 ∧ objetivo s=941 := by
    simp only [coste,objetivo,if_pos (by unfold s; omega : s%2=0)]
    trivial
  have hh := pendiente hs (by decide : 1%2=1) (by rw [he.1]; decide)
  obtain ⟨ha,hb⟩ := exacto hs (by decide : 1%2=1)
  rw [he.1] at ha hb
  rw [he.2] at hb
  refine ⟨hh.1,hh.2,ha,hb.mpr ?_⟩
  have hv := FijoP.fijo (k:=10) (s:=8) (by decide) 1 (s-8)
  rw [show 8+(s-8)=s by omega] at hv
  have hu : 3^(256*r)%2^10=1 := by
    clear hv hh ha hb he hs s
    induction r with
    | zero => decide
    | succ r ih =>
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]
  change z s 1%2^10=941
  unfold z
  rw [show 188+(s-300)/2=220+256*r by unfold s; omega,Nat.mul_mod,hv,
      Nat.pow_add,Nat.mul_mod (3^220),hu]
  decide +kernel

theorem descenso (v : Nat) :
    let n := 12+2^143*v
    Apto 143 0 2 (U (n+6)) (U (n+7)) := by
  have base18 : Apto 143 0 2 (U 18) (U 19) := by unfold Apto; decide +kernel
  have he (a : Nat) : U (12+2^143*v+a)=U (12+a)+2^143*(9^(12+a)*FijoP.Q 143 v) := by
    rw [show 12+2^143*v+a=12+a+2^143*v by omega,suma]
  dsimp only
  rw [he,he]
  change Apto 143 0 2 (U 18+_) (U 19+_)
  unfold Apto
  rw [trasladar,trasladar,Transporte.peso_correr,Transporte.peso_correr,base18.1,base18.2]
  refine ⟨?_,rfl⟩
  rw [show peso 143 (U 18)=peso 143 (U 19)+2 by have := base18.2; omega,
      Nat.pow_add,Nat.mul_assoc,Nat.mul_comm (3^2) (9^_ * _),Nat.mul_right_comm (9^_)]

theorem dos_menos (v : Nat) :
    let a := A (12+2^143*v)
    iterar (a+3+143) (M a)=iterar (a-2+3+143) (M (a-2)) := by
  let n := 12+2^143*v
  have hh (m : Nat) : iterar (A m+3) (M (A m))=U (m+7) := by
    have ha : 1≤m+7 := by omega
    rw [show A m+3=A m+2+1 by omega,sumar _ 1,sumar,cima,
      show A m=2*(m+7)-1 by unfold A; omega,a_rama ha,doble]
    simp [iterar,T]
  change iterar (A n+3+143) _=iterar (A n-2+3+143) _
  rw [sumar _ 143,sumar _ 143 (M (A n-2)),show A n-2=A (n-1) by unfold A n; omega,
      hh,hh,show n-1+7=n+6 by unfold n; omega]
  exact (descenso v).1.symm

#print axioms representante
#print axioms pendiente
#print axioms uno
#print axioms descenso
#print axioms dos_menos
end ExponenteDoce
