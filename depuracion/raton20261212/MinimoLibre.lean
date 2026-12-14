/- Primer encuentro exacto, permitiendo cualquier salto d≥1. -/
import DemoraComun
namespace Libres
open Salidas SieteRelojes Fuego

theorem ultimo {z w b t : Nat} (hw : 0<w) (he : z+w=3^b*t) :
    ∃ p u, u≤3*w ∧ 2*T z+u=3^p*t ∧ (u=1 → z=2*T z) := by
  by_cases h : z%2=0
  · refine ⟨b,w,by omega,?_,?_⟩ <;> unfold T <;> rw [if_pos h] <;> omega
  refine ⟨b+1,3*w-1,by omega,?_,by omega⟩
  rw [Nat.pow_succ',Nat.mul_assoc,←he]
  unfold T
  rw [if_neg h]
  omega

theorem impar_contra_par {t X u v a b : Nat} (ht : 0<t) (hu : u<t) (hv : 2*v<t)
    (he : 2*X+u=3^a*t) (hf : X+v=b*t) : False := by
  have hh : 2*X+2*v=(2*b)*t := by rw [Nat.mul_assoc]; omega
  have ha := PuentesP.residuos hu hv he hh
  have hp := Nat.eq_of_mul_eq_mul_right ht (show 3^a*t=(2*b)*t by omega)
  have hb : 3^a%2=1 := by rw [Nat.pow_mod]; simp
  omega

theorem fase_dos {A : Nat} (ha : 0<A) : huella A 2=(1,A-1) := by
  cases A with
  | zero => omega
  | succ k => rw [huella,show U 2=1 by decide,PruebaM.unos]; rfl

theorem suma_dos {x A t : Nat} (ha : 0<A) (he : x+2=2^A*t) :
    iterar A x+1=3^(A-1)*t := datos (fase_dos ha) _ _ he

theorem un_paso {x A t : Nat} (hx : 0<x) (ha : 0<A) (he : x+2=2^A*t)
    (ht : 24*2^A<t) (ho : t%2=1) : Demora x (A+1) := by
  intro d hd i j hi hj hg
  have h0 : 0<2^A := Nat.pow_pos (by decide)
  have h1 := suma_dos ha he
  have par : iterar A x=2*iterar (A+1) x := by
    have hu : (3^(A-1)*t)%2=1 := by
      rw [Nat.mul_mod,ho,Nat.pow_mod]; simp
    rw [←h1] at hu
    rw [sumar]
    change iterar A x=2*T (iterar A x)
    unfold T
    split <;> omega
  have h2 : 2*iterar (A+1) x + 1=3^(A-1)*t := by omega
  let k := min j A
  let w := (huella k (origen 2 d)).1
  let s := (huella k (origen 2 d)).2 + 2*d
  have hk : k≤A := Nat.min_le_right _ _
  have div : x+2=2^k*(2^(A-k)*t) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hk,he]
  have hb : iterar k (destino x d)+w=3^s*(2^(A-k)*t) :=
    visitante (d:=d) (datos (e:=k) (h:=origen 2 d)
      (b:=w) (s:=(huella k (origen 2 d)).2) rfl)
      (Fuego.forma (h:=2) (d:=d) (by decide)) (by decide) div
  have hy := congrArg (2^k * ·) hb
  rw [Nat.mul_left_comm,←div] at hy
  have hu := controlar (by decide : 0<2) hd rfl rfl hy
  change w*x≤2*iterar k (destino x d) at hu
  have hprev : iterar k (destino x d) ≤ 2*iterar i x := by
    rw [hg]
    by_cases hj' : j≤A
    · rw [show k=j by unfold k; omega]
      omega
    rw [show k=A by unfold k; omega,show j=A+1 by omega,sumar]
    change iterar A (destino x d) ≤ 2*T (iterar A (destino x d))
    unfold T
    split <;> omega
  have hl := Nat.le_trans (crece i x)
    (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) hi))
  rw [Nat.pow_succ',Nat.mul_assoc] at hl
  have hm : 3*w<t := by
    have hc : w*x≤(8*2^A)*x := by rw [Nat.mul_assoc]; omega
    have := Nat.le_of_mul_le_mul_right hc hx
    omega
  by_cases hj' : j≤A
  · by_cases hi' : i≤A
    · have := Nat.pow_le_pow_right (by decide : 1≤2) hi'
      exact separar hx (Or.inr rfl) he hd hi' hj' (by omega) hg
    rw [show i=A+1 by omega] at hg
    rw [show k=j by unfold k; omega,←hg,←Nat.mul_assoc] at hb
    exact impar_contra_par (by omega) (by omega) (by omega : 2*w<t) h2 hb
  have hw : 0<w := by
    have ht' := (cotas (origen 2 d) k).1
    have hf := (grande (by decide : 0<2) hd).1
    have := Nat.mul_pos (Nat.two_pow_pos (huella k (origen 2 d)).2)
      (by omega : 0<origen 2 d)
    exact Nat.pos_of_ne_zero (by intro he'; change (huella k (origen 2 d)).1=0 at he'
                                 rw [he',Nat.mul_zero] at ht'; omega)
  rw [show k=A by unfold k; omega,Nat.sub_self,Nat.pow_zero,Nat.one_mul] at hb
  obtain ⟨p,u,hu',hp,hf⟩ := ultimo hw hb
  rw [show j=A+1 by omega,sumar] at hg
  change iterar i x=T (iterar A (destino x d)) at hg
  rw [←hg] at hp
  by_cases hi' : i≤A
  · have ha' := imitar i 2 x (2^(A-i)*t) (by
      rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hi',he])
    rw [←Nat.mul_assoc] at ha'
    have := (corta (h:=2) (Or.inr rfl) i).2
    exact impar_contra_par (by omega) (by omega : u<t)
      (by omega : 2*(huella i 2).1<t) hp ha'
  rw [show i=A+1 by omega] at hp hg
  have hh := PuentesP.residuos (by omega : u<t) (by omega : 1<t) hp h2
  have hfinal := hf hh
  rw [←hg] at hfinal
  exact separar hx (Or.inr rfl) he hd (Nat.le_refl _) (Nat.le_refl _) (by omega)
    (par.trans hfinal.symm)

#print axioms un_paso

theorem exacto {x A t : Nat} (hx : 0<x) (ha : 4≤A) (he : x+2=2^A*t)
    (ht : 24*2^A<t) (hr : (3^(A-2)*t)%4=3) :
    Demora x (A+1) ∧ iterar (A+2) x=iterar (A+2) (destino x 1) := by
  have ho : t%2=1 := by
    have hu : (3^(A-2)*t)%2=1 := by omega
    rw [Nat.mul_mod,Nat.pow_mod] at hu
    simp at hu
    exact hu
  have z : huella A (origen 2 1)=(1,A-4) := by
    rw [show A=4+(A-4) by omega,partir,show huella 4 (origen 2 1)=(1,0) by decide]
    simp [PruebaM.unos]
  have hf := visitante (d:=1) (datos z) (Fuego.forma (by decide)) (by decide) he
  rw [show A-4+2*1=A-2 by omega] at hf
  have hg := suma_dos (by omega : 0<A) he
  rw [show A-1=(A-2)+1 by omega,Nat.pow_succ',Nat.mul_assoc] at hg
  have h2 : iterar 2 (3^(A-2)*t-1)=iterar 2 (3*(3^(A-2)*t)-1) := by
    generalize 3^(A-2)*t=v at hr ⊢
    rw [iterar,paso (2*(v/4)+1) (by omega),iterar,paso (3*(v/4)+2) (by omega),
      iterar,iterar,paso (6*(v/4)+4) (by omega),iterar,paso (3*(v/4)+2) (by omega)]
    rfl
  refine ⟨un_paso hx (by omega) he ht ho,?_⟩
  rw [sumar,sumar,show iterar A x=3*(3^(A-2)*t)-1 by omega,
    show iterar A (destino x 1)=3^(A-2)*t-1 by omega]
  exact h2.symm

#print axioms exacto

theorem exactos_pares (x N A : Nat) (hx : x%2=0) (hn : A+4≤N) (ha : 4≤A) :
    ∃ l, N≤l ∧ l<N+2^(A+1) ∧ Demora (destino x l) (A+1) ∧
      iterar (A+2) (destino x l)=iterar (A+2) (destino x (l+1)) := by
  let c := 3^(A-2)%4
  have hc : c=1 ∨ c=3 := by
    have hu : 3^(A-2)%2=1 := by rw [Nat.pow_mod]; simp
    unfold c
    omega
  let r := 2^A*(4-c)-2
  have hp : 2≤2^A := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : 1≤A)
  have hr : r+2=2^A*(4-c) := Nat.sub_add_cancel
    (Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega)))
  have hb : r<2^(A+2) := by
    rw [Nat.pow_add]
    have := Nat.mul_le_mul_left (2^A) (by omega : 4-c≤4)
    omega
  have he : destino x N%2=r%2 := by
    obtain ⟨q,_,hq⟩ := CotaRama.avanzar x N
    rw [show A=A-1+1 by omega,Nat.pow_succ',Nat.mul_assoc] at hr
    omega
  obtain ⟨i,z,hi,hz⟩ := alcanzar (by omega : 0<A+2) hb he
  rw [CotaRama.concatenar,Nat.pow_add,Nat.mul_assoc,show 2^2=4 by decide] at hz
  let t := 4-c+4*z
  have hf : destino x (N+i)+2=2^A*t := by
    unfold t
    rw [Nat.mul_add]
    omega
  have hg : 24*2^A<t := by
    have ht := creceR (destino x (N+i-(A+3+1))) (A+3)
    rw [CotaRama.concatenar,Nat.sub_add_cancel (by omega : A+3+1≤N+i),
      Nat.pow_add,show 2^3=8 by decide,Nat.mul_comm (2^A) 8,Nat.mul_assoc,
      Nat.mul_assoc 8 (2^A) 2,Nat.mul_left_comm (2^A) 8,←Nat.mul_assoc (2^A) (2^A)] at ht
    apply Nat.lt_of_mul_lt_mul_left (a:=2^A)
    rw [Nat.mul_left_comm,←hf]
    omega
  have hu : (3^(A-2)*t)%4=3 := by
    rw [Nat.mul_mod]
    change (c*(t%4))%4=3
    unfold t
    rcases hc with h|h <;> rw [h] <;> omega
  have hpos := Nat.mul_le_mul_right t hp
  obtain ⟨hs,hs'⟩ := exacto (by omega) ha hf hg hu
  rw [CotaRama.concatenar] at hs'
  rw [show A+2-1=A+1 by omega] at hi
  exact ⟨N+i,by omega,by omega,hs,hs'⟩

#print axioms exactos_pares
end Libres
