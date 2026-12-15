/- Una misma familia en cada resto pendiente. Para todo L una terna
   certifica la reducción sin que F pueda certificarla hasta L pasos más. -/
import RigidezFinal
namespace RamaImpar
open Salidas Reinicios IgualdadIdentitaria
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

def Directa (n h : Nat) : Prop :=
  ∃ b B j, (∀ t, b+B*t < n+9*2^h*t) ∧
    ∀ t, iterar j (b+B*t)=iterar h (n+9*2^h*t)

theorem avanza {n h : Nat} (v : Directa n h) (k : Nat) : Directa n (h+k) := by
  obtain ⟨b,B,j,l,e⟩ := v
  refine ⟨b,B*2^k,j+k,?_,?_⟩
  · intro t
    rw [Nat.pow_add,←Nat.mul_assoc 9, Nat.mul_assoc B,Nat.mul_assoc (9*2^h)]
    exact l _
  · intro t
    rw [Nat.pow_add,←Nat.mul_assoc 9,Nat.mul_assoc B,Nat.mul_assoc (9*2^h),
        Salidas.sumar,Salidas.sumar h,e]

theorem directaOrigen {n h : Nat} (v : Directa n h) :
    ∃ m j, m<n ∧ Alcanza h (peso h n+2) (iterar h n) m j := by
  obtain ⟨b,B,j,l,e⟩ := v
  have a := presupuestoAfin (p:=peso h n+2) (y:=iterar h n) (j:=j) (b:=b)
    (pendiente l) (fun t => (e t).trans (alzarNueve h n t).1) 0
  have m := l 0
  simp only [Nat.mul_zero,Nat.add_zero] at m a
  exact ⟨b,j,m,a⟩

theorem construccion29 (r d L K : Nat) :
    ∃ n q t, K<n ∧ 5≤n ∧ n%589824=r%589824 ∧
      iterar 16 n+1=2^(9+d)*q ∧ 3^d*q=288248217+2^29*t ∧
      2^L ∣ 7703991+3^15*t := by
  let p := peso 16 r+2
  let A := iterar 16 r+1+3^p*(K+1)
  obtain ⟨u,v,e⟩ := ajustar A 0 (3^p) (9+d) (imparTres _)
  rw [Nat.zero_add] at e
  obtain ⟨w,t,f⟩ := ajustar (3^d*v) 288248217 (3^(d+p)) 29 (imparTres _)
  obtain ⟨c,g,h⟩ := ajustar (7703991+3^15*t) 0 (3^(15+(d+p))) L (imparTres _)
  let j := w+2^29*c
  let b := K+1+u+2^(9+d)*j
  let n := r+9*2^16*b
  let q := v+3^p*j
  let t1 := t+3^(d+p)*c
  have y : iterar 16 n+1=2^(9+d)*q := by
    unfold n q b
    rw [(alzarNueve 16 r _).1]
    change iterar 16 r+3^p*(K+1+u+2^(9+d)*j)+1=_
    rw [Nat.mul_add,Nat.mul_add _ (K+1),Nat.mul_add (2^(9+d)) v,
        show 3^p*(2^(9+d)*j)=2^(9+d)*(3^p*j) by ac_rfl]
    unfold A at e
    omega
  have x : 3^d*q=288248217+2^29*t1 := by
    unfold q t1 j
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add,Nat.mul_add (3^(d+p)),
        show 3^(d+p)*(2^29*c)=2^29*(3^(d+p)*c) by ac_rfl]
    omega
  have i : 2^L ∣ 7703991+3^15*t1 := by
    refine ⟨g,?_⟩
    unfold t1
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add]
    omega
  have l : K<n ∧ 5≤n ∧ n%589824=r%589824 := by unfold n b; omega
  exact ⟨n,q,t1,l.1,l.2.1,l.2.2,y,x,i⟩

theorem espera29 {r s : Nat} (a : r%589824 ∈ QuinceMenos.pendientes)
    (L K : Nat) (hs : 109≤s) :
    ∃ n q t, K<n ∧ 5≤n ∧ n%589824=r%589824 ∧
      iterar 16 n+1=2^s*q ∧ 3^(s-9)*q=288248217+2^29*t ∧
      2^L ∣ 7703991+3^15*t ∧
      (∃ m, 0<m ∧ m<n ∧ Identicos n m) ∧
      ∀ h≤16+s+29+L, ¬ Directa n h := by
  obtain ⟨n,q,t,l,k,e,x,b,c⟩ := construccion29 r (s-9) L K
  have sd : s=9+(s-9) := by omega
  rw [← sd] at x
  refine ⟨n,q,t,l,k,e,x,b,c,salida29 k sd x b,?_⟩
  intro h hh v
  have u := avanza v (16+s+29+L-h)
  rw [Nat.add_sub_of_le hh,Nat.add_assoc (16+s) 29 L] at u
  obtain ⟨m,j,y,z⟩ := directaOrigen u
  have := directa29 (by rw [e]; exact a) hs sd x b c z
  omega

#print axioms avanza
#print axioms directaOrigen
#print axioms construccion29
#print axioms espera29
end RamaImpar
