import HormigasPaso

/- Coste adicional de reunir dos órbitas tras fijar sus primeros j bits.
   Primero se lleva la diferencia de pesos a cero. -/
namespace HormigasTorre
open HormigasPaso Reinicios Salidas

theorem invertir {n : Nat} {g d : Int} (h : Fuerza n g d) : Fuerza n (-g) (-d) := by
  induction h with
  | fin => exact .fin
  | @sigue k g d i hi _ ih =>
    let b:=otro d i
    have hb : b < 2 := by unfold b otro; omega
    have ob : otro (-d) b = i := by unfold b otro; omega
    have eq : nivel (-g) b i = -nivel g i b := by unfold nivel; omega
    have en : exponente (-g) b i = exponente g i b := by
      unfold exponente nivel
      omega
    have ec : cambio (-g) (-d) b = -cambio g d i := by
      have e:=doble (-g) (-d) b
      have f:=doble g d i
      rw [ob,en] at e
      change 2*cambio g d i = P (exponente g i b)*d+fijo g i b at f
      simp only [fijo,eq,Int.neg_neg,Int.mul_neg] at e f
      omega
    apply Fuerza.sigue hb
    rw [ec,altura,ob,eq]
    exact ih

def orden (k : Nat) : Nat :=
  if k=0 then 0 else if k%2=1 then 1 else orden (k/2)+1+(k/2)%2
termination_by k
decreasing_by omega

def coste : Nat → Nat
  | 0 => 0
  | k+1 => coste k + (orden (k+1)+1)

theorem impar_orden (k : Nat) : orden (2*k+1)=1 := by
  rw [orden,ite_eq_right (by omega),ite_eq_left (by omega)]

theorem par_orden (k : Nat) (h : 0<k) : orden (2*k)=orden k + 1+k%2 := by
  rw [orden,ite_eq_right (by omega),ite_eq_right (by omega),show 2*k/2=k by omega]

theorem coste_par (m : Nat) : coste (2*m) = coste m + 3*m + (m+1)/2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h:=par_orden (m+1) (by omega)
    rw [show 2*(m+1)=2*m+1+1 by omega] at h ⊢
    rw [coste,coste,impar_orden,h,ih,coste]
    omega

theorem coste_total (k : Nat) : 2*coste k ≤ 7*k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k=0
    · subst k; decide
    let m:=k/2
    have h:=ih m (by unfold m; omega)
    have t:=coste_par m
    rcases (show k=2*m ∨ k=2*m+1 by unfold m; omega) with a|a
    · rw [a]; omega
    · rw [a,coste,impar_orden]; omega

theorem resto (k : Nat) : P k % 8 = 1+2*(k%2 : Nat) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [potencia,show P 1=3 by rfl]
    rcases Nat.mod_two_eq_zero_or_one k with r|r <;> omega

theorem exacto (k : Nat) (hk : 0<k) :
    ∃ z : Int, z%2=1 ∧ P k-1=2^orden k*z := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    let m:=k/2
    have r:=resto k
    rcases (show k=2*m+1 ∨ k=2*m by unfold m; omega) with a|a
    · have e : orden k=1 := by rw [a,impar_orden]
      rw [e]
      exact ⟨(P k-1)/2,by omega,by omega⟩
    have hm : 0<m := by omega
    obtain ⟨z,hz,h⟩:=ih m (by omega) hm
    have q:=resto m
    obtain ⟨w,hw,hw'⟩ : ∃ w : Int, w%2=1 ∧ P m+1=2^(1+m%2)*w := by
      rcases Nat.mod_two_eq_zero_or_one m with u|u
      · rw [u]
        exact ⟨(P m+1)/2,by omega,by omega⟩
      · rw [u]
        exact ⟨(P m+1)/4,by omega,by omega⟩
    refine ⟨z*w,by rw [Int.mul_emod,hz,hw]; rfl,?_⟩
    rw [a,par_orden m hm,Nat.add_assoc,Int.pow_add,show 2*m=m+m by omega,potencia]
    calc
      _ = (P m-1)*(P m+1) := by grind
      _ = _ := by rw [h,hw']; grind

theorem factor (s : Nat) (d : Int) :
    (∃ u≤s, ∃ w : Int, w%2=1 ∧ d=2^u*w) ∨ ∃ z : Int, d=2^(s+1)*z := by
  induction s generalizing d with
  | zero =>
    by_cases e : d%2=1
    · exact .inl ⟨0,Nat.le_refl _,d,e,by simp⟩
    exact .inr ⟨d/2,by omega⟩
  | succ s ih =>
    by_cases e : d%2=1
    · exact .inl ⟨0,by omega,d,e,by simp⟩
    rcases ih (d/2) with ⟨u,hu,w,hw,h⟩|⟨z,hz⟩
    · exact .inl ⟨u+1,by omega,w,hw,by rw [Int.pow_succ',Int.mul_assoc,←h]; omega⟩
    exact .inr ⟨z,by rw [Int.pow_succ',Int.mul_assoc,←hz]; omega⟩

theorem ceros {n : Nat} {g d : Int} (u : Nat) (h : Fuerza n g d) :
    Fuerza (u+n) g (2^u*d) := by
  induction u with
  | zero => simpa
  | succ u ih =>
    rw [Nat.succ_add,Int.pow_succ',Int.mul_assoc]
    apply Fuerza.sigue (i:=0) (by decide)
    have e : otro (2*(2^u*d)) 0 = 0 := by unfold otro; omega
    have c:=doble g (2*(2^u*d)) 0
    have a : nivel g 0 0 = g := by simp [nivel]
    have b : exponente g 0 0 = 0 := by simp [exponente,a]
    simp only [e,fijo,b,a,P,Int.natCast_zero,Int.mul_zero,Int.sub_zero,
        Nat.pow_zero,Int.natCast_one,Int.one_mul,Int.add_zero] at c
    rw [altura,e,a,show cambio g (2*(2^u*d)) 0=2^u*d by omega]
    exact ih

theorem ambos (k : Nat) (d : Int) (hd : d%2=0) :
    altura k d 1 = k ∧ 2*cambio k d 1 = 3*d+1-P k := by
  have b : otro d 1=1 := by unfold otro; omega
  have a : nivel k 1 1=k := by unfold nivel; omega
  have e : exponente k 1 1=1 := by unfold exponente; omega
  refine ⟨by rw [altura,b,a],?_⟩
  rw [doble,b,e,fijo,a,show (-(k:Int)).toNat=0 by omega,
    show (k:Int).toNat=k by omega,show P 1=3 by rfl,show P 0=1 by rfl]
  omega

theorem divide (u : Nat) (w : Int) : w.natAbs ≤ ((2:Int)^u*w).natAbs := by
  rw [Int.natAbs_mul,Int.natAbs_pow]
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem preparar (k : Nat) (hk : 0<k) (d : Int) :
    ∃ u ≤ orden k, ∃ w : Int, w%2=1 ∧ 2*w.natAbs ≤ 3*d.natAbs+3^k ∧
      ∀ n, Fuerza n k w → Fuerza (u+n) k d := by
  rcases factor (orden k) d with ⟨u,hu,w,hw,e⟩|⟨z,hz⟩
  · have a:=divide u w
    have z : 0 < (3:Nat)^k := Nat.pow_pos (by decide)
    rw [e]
    exact ⟨u,hu,w,hw,by omega,fun _ h => ceros u h⟩
  obtain ⟨x,hx,ex⟩:=exacto k hk
  have pos : 0 < orden k := by
    apply Classical.byContradiction; intro t
    rw [show orden k=0 by omega] at ex
    have := impar k
    omega
  obtain ⟨v,hv⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hv] at ex hz
  have hd : d%2=0 := by rw [hz,Int.pow_succ',Int.mul_assoc]; omega
  let w:=6*z-x
  obtain ⟨a,b⟩:=ambos k d hd
  have e : cambio k d 1 = 2^v*w := by
    rw [Int.pow_succ'] at ex
    rw [Int.pow_succ',Int.pow_succ' 2 v] at hz
    have eq : 2*(2^v*w) = 3*d+1-P k := by unfold w; grind
    omega
  refine ⟨v+1,by omega,w,by unfold w; omega,?_,?_⟩
  · have :=divide v w
    rw [←e] at this
    have hp : 0<P k := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
    unfold P at *
    omega
  intro n h
  rw [Nat.succ_add]
  apply Fuerza.sigue (i:=1) (by decide)
  rw [a,e]
  exact ceros v h

theorem bajar (k : Nat) (d : Int) :
    ∃ u ≤ orden (k+1)+1, ∃ e : Int, 4*(e.natAbs+3^k) ≤ 3*(d.natAbs+3^(k+1)) ∧
      ∀ n, Fuerza n k e → Fuerza (u+n) (k+1 : Nat) d := by
  obtain ⟨t,ht,w,hw,hw',f⟩:=preparar (k+1) (by omega) d
  have b : otro w 1=0 := by unfold otro; omega
  have a : nivel (k+1 : Nat) 1 0=(k:Int) := by unfold nivel; omega
  have e : exponente (k+1 : Nat) 1 0=0 := by unfold exponente; omega
  have eq:=doble (k+1 : Nat) w 1
  rw [b,e,fijo,a,show (k:Int).toNat=k by omega,show P 0=1 by rfl] at eq
  refine ⟨t+1,by omega,cambio (k+1 : Nat) w 1,?_,?_⟩
  · rw [Nat.pow_succ] at hw' ⊢
    unfold P at eq
    omega
  intro n h
  rw [show t+1+n=t+(n+1) by omega]
  apply f
  apply Fuerza.sigue (i:=1) (by decide)
  rwa [altura,b,a]

theorem torre (k : Nat) (d : Int) :
    ∃ u ≤ coste k, ∃ e : Int,
      4^k*(e.natAbs+1) ≤ 3^k*(d.natAbs+3^k) ∧
      ∀ n, Fuerza n 0 e → Fuerza (u+n) k d := by
  induction k generalizing d with
  | zero => exact ⟨0,by decide,d,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨u,hu,z,r,f⟩:=bajar k d
    obtain ⟨v,hv,e,s,t⟩:=ih z
    refine ⟨u+v,by rw [coste]; omega,e,?_,?_⟩
    · calc
        _ = 4*(4^k*(e.natAbs+1)) := by rw [Nat.pow_succ',Nat.mul_assoc]
        _ ≤ 4*(3^k*(z.natAbs+3^k)) := Nat.mul_le_mul_left _ s
        _ = 3^k*(4*(z.natAbs+3^k)) := Nat.mul_left_comm _ _ _
        _ ≤ 3^k*(3*(d.natAbs+3^(k+1))) := Nat.mul_le_mul_left _ r
        _ = 3^(k+1)*(d.natAbs+3^(k+1)) := by rw [←Nat.mul_assoc,Nat.pow_succ]
    intro n h
    rw [Nat.add_assoc]
    exact f (v+n) (t n h)

theorem ajustar (g d : Int) :
    ∃ u ≤ coste g.natAbs, ∃ e : Int,
      4^g.natAbs*(e.natAbs+1) ≤ 3^g.natAbs*(d.natAbs+3^g.natAbs) ∧
      ∀ n, Fuerza n 0 e → Fuerza (u+n) g d := by
  by_cases h : 0≤g
  · obtain ⟨u,hu,e,a,b⟩:=torre g.natAbs d
    rw [show (↑g.natAbs:Int)=g by omega] at b
    exact ⟨u,hu,e,a,b⟩
  obtain ⟨u,hu,e,a,b⟩:=torre g.natAbs (-d)
  rw [Int.natAbs_neg] at a
  refine ⟨u,hu,e,a,fun n f => ?_⟩
  have t:=invertir (b n f)
  rwa [Int.neg_neg,show -(↑g.natAbs:Int)=g by omega] at t

#print axioms coste_total
#print axioms ajustar

end HormigasTorre
