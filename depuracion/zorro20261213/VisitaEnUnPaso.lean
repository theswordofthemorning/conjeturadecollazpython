/- Un solo paso del menor basta para el enlace con espera arbitraria. -/
import ParesEnPie
namespace RamaImpar.VisitaUno
open Salidas Reinicios
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

def UnPaso (n h : Nat) : Prop :=
  ∃ m B, ∀ t, 0<m+B*t ∧ m+B*t<n+9*2^h*t ∧
    iterar 1 (m+B*t)=iterar h (n+9*2^h*t)

theorem fisica {n x : Nat} (a : x%3=2) (b : 2*x≤3*n) :
    0<(2*x-1)/3 ∧ (2*x-1)/3<n ∧ iterar 1 ((2*x-1)/3)=x := by
  have e : (2*x-1)/3%2=1 := by omega
  simp [iterar,T,e]
  omega

theorem una {n h : Nat} (a : iterar h n%3=2) (b : 2*iterar h n≤3*n)
    (c : 2*3^peso h n≤3*2^h) : UnPaso n h := by
  refine ⟨(2*iterar h n-1)/3, 6*3^peso h n, fun t => ?_⟩
  rw [(alzarNueve h n t).1,Nat.pow_add]
  have l := Nat.mul_le_mul_right t c
  rw [Nat.mul_assoc, Nat.mul_assoc 3] at l
  rw [Nat.mul_right_comm (3^peso h n),Nat.mul_assoc 6,
      Nat.mul_assoc 9]
  let x := iterar h n+3^peso h n*t*3^2
  have p : x%3=2 := by unfold x; omega
  have q : 2*x≤3*(n+9*(2^h*t)) := by unfold x; omega
  have e : (2*iterar h n-1)/3+6*(3^peso h n*t)=(2*x-1)/3 := by unfold x; omega
  rw [e]
  exact fisica p q

theorem directa {n h : Nat} (a : UnPaso n h) : Directa n h := by
  obtain ⟨m,B,f⟩ := a
  exact ⟨m,B,1,fun t => (f t).2.1,fun t => (f t).2.2⟩

theorem desde {r h : Nat} (p : 0<r) (e : Firme r h) (a : iterar h r%3=2)
    (c : 2*3^peso h r<3*2^h) :
    ∃ t, UnPaso (r+9*2^h*t) h ∧ Adelanto (r+9*2^h*t) h := by
  let t := iterar h r
  let n := r+9*2^h*t
  have f : UnPaso n h := by
    unfold n
    apply una
    · rw [(alzarNueve h r t).1,Nat.pow_add,Nat.mul_right_comm (3^peso h r)]
      omega
    · rw [(alzarNueve h r t).1,Nat.pow_add,Nat.mul_right_comm (3^peso h r),Nat.mul_assoc 9]
      have q := Nat.mul_le_mul_right t c
      rw [Nat.succ_mul,Nat.mul_assoc 2,Nat.mul_assoc 3] at q
      unfold t at *
      omega
    · rw [(alzarNueve h r t).2]
      omega
  exact ⟨t,f,esperaFirme (by omega) (trasladaFirme e t) (directa f)⟩

theorem divideCuatro {x : Nat} (b : peso 2 x=0) :
    4*iterar 2 x=x := by
  have a : x%2=0 ∧ T x%2=0 := by simp [peso] at b; omega
  have c : (x/2)%2=0 := by simpa [T,a.1] using a.2
  simp [iterar,T,a.1,c]
  omega

theorem lectura {r h s : Nat} (p : 0<r) (e : Firme r h) (g : 0<s)
    (a : 2^(h+s+2)≤3^(peso h r+s)) (b : 2*3^(peso h r+s)<3*2^(h+s+2)) :
    ∃ i, UnPaso (r+9*2^h*i) (h+s+2) ∧ Adelanto (r+9*2^h*i) (h+s+2) := by
  obtain ⟨i,q,_,v⟩ := tomarRacha r h s
  let n := r+9*2^h*i
  have f : Firme n (h+s) := by
    simpa only [Nat.mul_zero,Nat.add_zero] using alargarFirme e (l:=0) (by omega) v 0
  have w : peso (h+s) n=peso h r+s := by
    rw [sumaPesos,pesoUnos (show 2^s∣iterar h n+1 from ⟨q,v⟩)]
    exact congrArg (·+s) (alzarNueve h r i).2
  rw [←w] at a b
  obtain ⟨u,_,f2,w2⟩ := alzarPares f a
  let m := n+9*2^(h+s)*u
  have par : peso 2 (iterar (h+s) m)=0 := by
    rw [sumaPesos,(alzarNueve _ _ _).2] at w2
    unfold m n at *
    omega
  have y : iterar (h+s+2) m%3=2 := by
    rw [Salidas.sumar,Salidas.sumar h s]
    have x := divideCuatro par
    rw [Salidas.sumar] at x
    have l := unos (rachaEnClase v u)
    obtain ⟨z,j⟩ := Nat.exists_eq_add_of_le (show 1≤s by omega)
    rw [show 3^s=3*3^z by rw [j,Nat.pow_add,Nat.pow_one],Nat.mul_assoc 3] at l
    unfold m n at x ⊢
    omega
  obtain ⟨t,t1,t2⟩ := desde (show 0<m by unfold m n; omega) f2 y (by rw [w2]; exact b)
  refine ⟨i+2^s*(u+2^2*t),?_⟩
  rw [Nat.mul_add (9*2^h),←Nat.add_assoc r,←desplazarOrigen,
      Nat.mul_add (9*2^(h+s)),←Nat.add_assoc,←desplazarOrigen]
  exact ⟨t1,t2⟩

theorem elige {h w : Nat} (a : 2^h≤3^w) (b : 3^w<2^(h+1)) :
    ∃ s, 2≤s ∧ s≤4 ∧ 2^(h+s+2)≤3^(w+s) ∧ 2*3^(w+s)<3*2^(h+s+2) := by
  rw [Nat.pow_succ] at b
  by_cases e : 16*2^h≤9*3^w
  · refine ⟨2,by decide,by decide,?_⟩
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_add]
    omega
  by_cases f : 32*2^h≤27*3^w
  · refine ⟨3,by decide,by decide,?_⟩
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_add]
    omega
  refine ⟨4,by decide,by decide,?_⟩
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add]
  omega

theorem unoPorPeso {r h : Nat} (p : 0<r) (e : Firme r h) :
    ∃ i H, (3^peso h r).log2+4≤H ∧ H≤(3^peso h r).log2+6 ∧
      UnPaso (r+9*2^h*i) H ∧ Adelanto (r+9*2^h*i) H := by
  have a : h≤(3^peso h r).log2 :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr (pesaFirme e)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le a
  have b : 2^(h+j)≤3^peso h r := by
    rw [←hj]
    exact Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have c : 3^peso h r<2^(h+j+1) := by rw [←hj]; exact Nat.lt_log2_self
  obtain ⟨u,_,f,w⟩ := alzarPares e b
  obtain ⟨s,l,g,m,n⟩ := elige b c
  rw [←w] at m n
  obtain ⟨t,x,y⟩ := lectura (by omega) f (by omega : 0<s) m n
  refine ⟨u+2^j*t,h+j+s+2,by omega,by omega,?_⟩
  rw [Nat.mul_add (9*2^h),←Nat.add_assoc r,←desplazarOrigen]
  exact ⟨x,y⟩

#print axioms fisica
#print axioms desde
#print axioms lectura
#print axioms elige
#print axioms unoPorPeso
end RamaImpar.VisitaUno
