/- Los dos restos del octavo nivel se realizan en cualquier progresión
   módulo 589824, para cada longitud fija y por encima de todo umbral. -/
import SalidaFamilias
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 1500000
attribute [local irreducible] iterar peso T

theorem imparTres (p : Nat) : 3^p%2=1 := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [Nat.pow_succ]
    omega

theorem ajustar (a b m h : Nat) (impar : m%2=1) :
    ∃ u t, a+m*u=b+2^h*t := by
  induction h with
  | zero =>
    have p := Nat.mul_le_mul_right b (show 1≤m by omega)
    rw [Nat.one_mul] at p
    exact ⟨b,a+m*b-b,by omega⟩
  | succ h ih =>
    obtain ⟨u,t,e⟩ := ih
    by_cases par : t%2=0
    · refine ⟨u,t/2,?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc,show 2*(t/2)=t by omega]
      exact e
    · refine ⟨u+2^h,(t+m)/2,?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add,←Nat.add_assoc,e,Nat.mul_comm m (2^h),
          show 2*((t+m)/2)=t+m by omega,Nat.mul_add (2^h),Nat.add_assoc]

theorem abundancia (r d z L : Nat) (a : z=2079340 ∨ z=2091214) :
    ∃ n q t, L<n ∧ n%589824=r%589824 ∧
      iterar 16 n+1=2^(8+d)*q ∧ 3^d*q=z+2^21*t+1 ∧ Gana n := by
  let p := peso 16 r+2
  let A := iterar 16 r+1+3^p*(L+1)
  obtain ⟨u,v,e⟩ := ajustar A 0 (3^p) (8+d) (imparTres _)
  rw [Nat.zero_add] at e
  obtain ⟨w,t,f⟩ := ajustar (3^d*v) (z+1) (3^(d+p)) 21 (imparTres _)
  let b := L+1+u+2^(8+d)*w
  let n := r+9*2^16*b
  let q := v+3^p*w
  have y : iterar 16 n+1=2^(8+d)*q := by
    unfold n q b
    rw [(alzarNueve 16 r _).1]
    change iterar 16 r+3^p*(L+1+u+2^(8+d)*w)+1=_
    rw [Nat.mul_add,Nat.mul_add _ (L+1),Nat.mul_add (2^(8+d)),
        show 3^p*(2^(8+d)*w)=2^(8+d)*(3^p*w) by ac_rfl]
    unfold A at e
    omega
  have x : 3^d*q=z+2^21*t+1 := by
    unfold q
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add]
    omega
  have c : L<n ∧ 5≤n := by unfold n b; omega
  refine ⟨n,q,t,c.1,?_,y,x,ganaOcho c.2 y x a⟩
  unfold n
  omega

#print axioms ajustar
#print axioms abundancia
end RamaImpar
