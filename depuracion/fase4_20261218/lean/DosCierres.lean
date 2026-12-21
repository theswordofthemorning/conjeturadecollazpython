import FinDeRacha

/- Los dos cilindros binarios adicionales. -/
namespace DosCierres
open Salidas Reinicios UnSigno
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2048

theorem filas {j x c : Nat} (hc : 3^peso j x=3*c) (q : Nat) :
    let z:=iterar j x
    let w:=iterar j (x+2^j*q)
    w=z+3*c*q ∧ izquierda w=izquierda z+c*q ∧ derecha w=derecha z+9*c*q := by
  simpa only [Nat.mul_one] using tres_filas (u:=1) (j:=j) (x:=x) (c:=c)
    (by rwa [Nat.mul_one]) q

theorem dos {j x c y d a t e b : Nat}
    (hc : 3^peso j x=3*c) (h : iterar j x%3≠0)
    (l : 0<y ∧ y<x ∧ iterar d y=izquierda (iterar j x) ∧
      3^peso d y*a=c ∧ 2^d*a≤2^j)
    (r : 0<t ∧ t<x ∧ iterar e t=derecha (iterar j x) ∧
      3^peso e t*b=9*c ∧ 2^e*b≤2^j) (q : Nat) : socio (x+2^j*q) := by
  obtain ⟨p,u,v⟩:=filas hc q
  apply ambos (j:=j)
  · rw [p,Nat.mul_assoc]
    omega
  · rw [u]
    exact levantar l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2 q
  rw [v]
  exact levantar r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 q

theorem primera (q : Nat) : socio (652644807919+2^389*q) :=
  dos (c:=3^246) (y:=541570147367) (d:=2) (a:=3^244)
    (t:=500323321703) (e:=32) (b:=3^225)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q

theorem segunda_uno (q : Nat) : socio (142411890281151+2^390*q) :=
  dos (c:=3^246) (y:=132946406535663) (d:=0) (a:=3^246)
    (t:=122821001212671) (e:=30) (b:=3^227)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q

theorem segunda (q : Nat) : socio (142411890281151+2^389*q) := by
  by_cases a : q%2=0
  · have h:=segunda_uno (q/2)
    rw [show 390=389+1 by decide, Nat.pow_succ, Nat.mul_assoc,show 2*(q/2)=q by omega] at h
    exact h
  have e : iterar 389 142411890281151=265892813071327 := by decide +kernel
  obtain ⟨p,v,_⟩:=filas (j:=389) (x:=142411890281151) (c:=3^245) (by decide +kernel) q
  rw [e] at p v
  have r : signo (iterar 389 (142411890281151+2^389*q)) 0 0 := by
    rw [p]
    refine ⟨⟨?_,fun i hi => by omega⟩,?_⟩
    · rw [iterar,Nat.mul_assoc]; omega
    rw [iterar]
    have u : (3*3^245)%2=1 := by decide +kernel
    rw [Nat.add_mod,Nat.mul_mod,u]
    omega
  apply aprovechar r
  simp only [auxiliar,ite_true,v]
  exact levantar (y:=88630937690442) (l:=0) (a:=3^245)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) q

#print axioms primera
#print axioms segunda
end DosCierres
