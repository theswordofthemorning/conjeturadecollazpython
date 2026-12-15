/- Tritonas. Certificados de mejora directa con sustitución por el
   término intermedio, sin intercambio ordinario hasta el encuentro. -/
import IntermedioPeso
namespace Tritonas.Pesos
open TresMarcas.Ultimo TresMarcas.Ultimo.Potencias Salidas Reinicios

def SinCambio (j z : Nat) := ∀ i≤j, iterar i z ≠ 3*iterar i (3*z+2)+2

theorem despues {k z j g d i : Nat} (p : Directo k z j g d)
    (h : j+d≤2*k+i) (ij : i≤j) : iterar i z ≠ 3*iterar i (3*z+2)+2 := by
  obtain ⟨⟨⟨_,_,_,s⟩,m⟩,u⟩ := p
  have pos := Nat.pow_pos (by decide : 0<3) (n:=k+1)
  rcases s with ⟨_,v,_,r⟩|s
  · rcases m with ⟨_,a,_,e,_,q⟩|m
    · have mono := sumaPeso (a+1) (i-(a+1)) (3*z+2)
      rw [show a+1+(i-(a+1))=i by omega] at mono
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ij
      rw [sumar] at u v
      rw [sumaPeso] at r
      have b := Nat.pow_le_pow_right (by decide : 0<3)
        (show peso n (iterar i (3*z+2))≤k+1 by omega)
      intro eq
      have d := piso u
      have c := cota (j:=n) (x:=iterar i (3*z+2)) (b:=1) (by omega)
      omega
    omega
  omega

def previo (N t z : Nat) : Bool :=
  (List.range t).all fun i => decide ((iterar i z) % 2^(N-i) ≠
    (3*iterar i (3*z+2)+2) % 2^(N-i))

theorem parte {i N x : Nat} (h : i≤N) (b : Nat) :
    ∃ a, iterar i (x+2^N*b)=iterar i x+2^(N-i)*a := by
  rw [show 2^N*b=2^i*(2^(N-i)*b) by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le h]]
  rw [(alzar i _ _).1,Nat.mul_left_comm (3^_)]
  exact ⟨_,rfl⟩

theorem antes {N t z i : Nat} (v : previo N t z=true) (it : i<t) (tn : t≤N)
    (b : Nat) : iterar i (z+2^N*b) ≠ 3*iterar i (3*(z+2^N*b)+2)+2 := by
  have u := of_decide_eq_true (List.all_eq_true.mp v i (List.mem_range.mpr it))
  obtain ⟨a,p⟩ := parte (x:=z) (Nat.le_trans (Nat.le_of_lt it) tn) b
  obtain ⟨c,q⟩ := parte (x:=3*z+2) (Nat.le_trans (Nat.le_of_lt it) tn) (3*b)
  rw [show 3*(z+2^N*b)+2=3*z+2+2^N*(3*b) by grind,p,q,
    show 3*(iterar i (3*z+2)+2^(N-i)*c)+2 =
      3*iterar i (3*z+2)+2+2^(N-i)*(3*c) by grind]
  intro h
  apply u
  have e := congrArg (fun x => x%2^(N-i)) h
  simpa only [Nat.add_mul_mod_self_left] using e

theorem amplia {l z y : Nat} (h : Tramo l z y) (b : Nat) (e : 4 ∣ b) :
    Tramo l (z+2^l*(3*b)) (y+243*b) := by
  obtain ⟨l0,z0,d,m,a,p,c,q⟩ := h
  refine ⟨l0,by omega,?_,by omega,?_,?_,?_,?_⟩
  · rw [Nat.mul_left_comm]; omega
  · rw [(alzar l _ _).1,a,p]; omega
  · rwa [(alzar l _ _).2]
  · rw [show 3*(z+2^l*(3*b))+2=3*z+2+2^l*(9*b) by grind,
      (alzar l _ _).1,c,q]; omega
  rw [show 3*(z+2^l*(3*b))+2=3*z+2+2^l*(9*b) by grind,(alzar l _ _).2,q]


structure Caso where
  f : Fila
  i : Nat
  l : Nat
  z : Nat

def validaCaso (e : Caso) : Bool :=
  let f := e.f
  let y := f.z+2^f.L*(3*e.i)
  valida f && previo (e.l+f.L) (e.l+f.t) e.z &&
    decide (2≤f.L ∧ f.t≤f.L ∧ f.L≤f.j ∧ e.l+f.j≤2*f.k+1 ∧ f.h+f.d≤2*f.k ∧
      f.j-f.L<2^64 ∧ residuoEn (3^(f.g+4+1)) 64 (f.j-f.L)=
        iterar f.L (3*f.z+2)+3^f.g*(3*e.i) ∧
      0<e.l ∧ 0<e.z ∧ 3 ∣ e.z+1 ∧ y%4=0 ∧ iterar e.l e.z=9*y+8 ∧ peso e.l e.z=6 ∧
      iterar e.l (3*e.z+2)=y ∧ peso e.l (3*e.z+2)=3)

theorem familias {e : Caso} (v : validaCaso e=true) (n : Nat) :
    let s := 3^(e.f.g+4)*n
    ∃ z y, Directo (e.f.k+s) z (e.l+(e.f.j+2*s)) (e.f.g+4) e.f.d ∧
      Cruzado (e.f.k+s) y (e.f.j+2*s) e.f.g e.f.d ∧ Tramo e.l z y ∧
      SinCambio (e.l+(e.f.j+2*s)) z := by
  simp only [validaCaso,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨vf,pv⟩,ll,tl,lj,hj,hd,l,m,tr⟩ := v
  obtain ⟨a,h,p,u⟩ := baseDetallada vf
  obtain ⟨c,w⟩ := residuo l m
  rw [h,Nat.pow_add 3 e.f.g,Nat.add_assoc,Nat.mul_assoc (3^e.f.g),←Nat.mul_add] at w
  have h1 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3))
    (Nat.add_left_cancel w)
  let s := 3^(e.f.g+4)*n
  obtain ⟨r,d⟩ := periodo (e.f.g+4) n
  have de : 4^s=1+3^e.f.g*(3*(81*r)) := by
    unfold s; rw [d,Nat.pow_add,Nat.mul_assoc (3^e.f.g)]; congr 2; omega
  have pos := Nat.pow_pos (by decide : 0<3) (n:=e.f.k+1)
  have p1 : peso e.f.j (3*(e.f.z+2^e.f.L*(3*a))+2)+1=e.f.g := by
    rcases p.1.2.2.2 with t|t <;> omega
  have paso := (alza de u p1).1
  have pat := propaga p de
  let b := c+2^(e.f.j-e.f.L)*r
  have eq : e.f.z+2^e.f.L*(3*a)+2^e.f.j*(3*(81*r)) =
      e.f.z+2^e.f.L*(3*e.i)+243*(2^e.f.L*b) := by
    unfold b
    rw [show 3*a=3*e.i+243*c by omega,
      show 2^e.f.j=2^e.f.L*2^(e.f.j-e.f.L) by rw [←Nat.pow_add,Nat.add_sub_of_le lj]]
    grind
  have cy : Cruzado (e.f.k+s) (e.f.z+2^e.f.L*(3*e.i)+243*(2^e.f.L*b))
      (e.f.j+2*s) e.f.g e.f.d := by
    rw [←eq]
    refine ⟨pat,?_⟩
    rw [show 3*(e.f.z+2^e.f.L*(3*a)+2^e.f.j*(3*(81*r)))+2=
      3*(e.f.z+2^e.f.L*(3*a))+2+2^e.f.j*(3^1*(3*(81*r))) by grind]
    exact paso
  have f := amplia (l:=e.l) (z:=e.z) (y:=e.f.z+2^e.f.L*(3*e.i)) tr (2^e.f.L*b)
    (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 ll) b)
  rw [Nat.mul_left_comm 3 (2^e.f.L),←Nat.mul_assoc (2^e.l),←Nat.pow_add] at f
  have dir := antepone cy f (by omega) (by omega)
  refine ⟨_,_,dir,cy,f,?_⟩
  intro i ij
  by_cases a : i<e.l+e.f.t
  · exact antes pv a (by omega) _
  apply despues dir _ ij
  unfold Fila.j at *
  omega

#print axioms despues
#print axioms antes
#print axioms familias
end Tritonas.Pesos
