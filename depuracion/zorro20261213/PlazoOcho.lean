/- Reloj propio para un acceso por 8. Se emplean sólo números naturales. -/
import EntradaOcho

namespace PlazoOcho
open Salidas Copa FalloMenor
set_option exponentiation.threshold 512

theorem subida {N m : Nat} (c : 171*m≤100*N) : 2^(N+m)≤3^N := by
  apply (Nat.pow_le_pow_iff_left (by decide : 171≠0)).mp
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (N+m),Nat.mul_comm N 171]
  have t := Nat.pow_le_pow_left (by decide +kernel : 2^271≤3^171) N
  rw [← Nat.pow_mul,← Nat.pow_mul] at t
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 171*(N+m)≤271*N)) t

theorem doble {n r : Nat} (p : 2^n*3^r≤3^n) : 2*r≤n := by
  have t := Nat.mul_le_mul p p
  rw [show 2^n*3^r*(2^n*3^r)=4^n*3^(2*r) by
    rw [← Nat.mul_assoc, Nat.mul_right_comm (2^n), ← Nat.pow_add, ← Nat.two_mul,
        Nat.pow_mul 2 2,Nat.mul_assoc,← Nat.pow_add,← Nat.two_mul]] at t
  have s := Nat.le_trans t (Nat.mul_le_mul_right (3^n) (Nat.pow_le_pow_left (by decide : 3≤4) n))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    (Nat.le_of_mul_le_mul_left s (Nat.pow_pos (by decide)))

theorem plazo (m : Nat) :
    ∃ a r, 0<r ∧ 2^m≤3^(r-1) ∧ 3^(r-1)<3*2^m ∧ 2^(a+2*r)≤3^(a+r) ∧
      a+2*r+6=(171*m+99)/100+12 := by
  let N := (171*m+99)/100
  obtain ⟨w,l,u⟩ := CosteAcceso.reserva m
  let r := w+1
  have t := subida (N:=N) (m:=m) (by unfold N; omega)
  have v : 2^(N+6)*3^r≤3^(N+6) := by
    have s := Nat.mul_le_mul_left (2^N) (Nat.le_of_lt u)
    rw [Nat.mul_left_comm (2^N) 3,← Nat.pow_add] at s
    unfold r
    rw [Nat.add_comm N 6,Nat.pow_add 2 6,Nat.pow_add 3 6,Nat.pow_succ' (m:=3),
        Nat.mul_assoc, Nat.mul_left_comm (2^N) 3]
    omega
  have g := doble v
  refine ⟨N+6-2*r,r,by unfold r; omega,l,u,?_,by unfold N at *; omega⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=r) (by decide : 0<3))
  rw [← Nat.pow_add, show N+6-2*r+r+r=N+6 by omega,
      show N+6-2*r+2*r=N+6 by omega]
  exact v

theorem codigo {a : Nat} : ∃ u, 0<u ∧ u<27 ∧ (2^a*u)%27=7 := by
  let u := (14^a*7)%27
  have s : (2^a*u)%27=7 := by
    unfold u
    rw [Nat.mul_mod, Nat.mod_mod,← Nat.mul_mod,← Nat.mul_assoc,← Nat.mul_pow,
        Nat.mul_mod,Nat.pow_mod]
    change ((1:Nat)^a%27*(7%27))%27=7
    simp
  have p : 0<u := by
    by_cases e : 0<u
    · exact e
    rw [show u=0 by omega,Nat.mul_zero] at s
    omega
  exact ⟨u,p,Nat.mod_lt _ (by decide),s⟩

theorem clase (a r : Nat) :
    ∃ t v l, t<3^(a+6) ∧ 27*l+7=2^(a+4)*v ∧ 3^(a+3)*v=1+2^(2+2*r)*t := by
  obtain ⟨u,p,g,s⟩ := codigo (a:=a+4)
  have d : 3^(a+3)*27=3^(a+6) := by rw [show a+6=a+3+3 by omega,Nat.pow_add 3 (a+3)]
  have f : (3^(a+6))%2=1 := by rw [Nat.pow_mod]; simp
  obtain ⟨z,t,h,j⟩ := CosteAcceso.levantar (2+2*r) (3^(a+6)) (3^(a+3)*u-1) f
  let v := u+27*z
  have e : 3^(a+3)*v=1+2^(2+2*r)*t := by
    unfold v
    rw [Nat.mul_add,← Nat.mul_assoc,d]
    have := Nat.mul_pos (Nat.pow_pos (n:=a+3) (by decide : 0<3)) p
    omega
  have w : t<3^(a+6) := by
    have b := Nat.mul_le_mul_left 27 (show z+1≤2^(2+2*r) by omega)
    rw [Nat.mul_add,Nat.mul_one] at b
    have y := Nat.mul_lt_mul_of_pos_left (show v<27*2^(2+2*r) by unfold v; omega)
      (Nat.pow_pos (n:=a+3) (by decide : 0<3))
    rw [← Nat.mul_assoc  _ 27,d, Nat.mul_comm (3^(a+6)),e] at y
    exact Nat.lt_of_mul_lt_mul_left (by omega : 2^(2+2*r)*t < 2^(2+2*r)*3^(a+6))
  refine ⟨t,v,(2^(a+4)*v)/27,w,?_,e⟩
  have y : 2^(a+4)*v%27=7 := by
    unfold v
    rw [Nat.mul_add,Nat.mul_left_comm (2^(a+4)) 27,
        Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 27 _),s]
  omega

theorem trasladar {a r t l v : Nat} (p : 27*l+7=2^(a+4)*v)
    (q : 3^(a+3)*v=1+2^(2+2*r)*t) (z : Nat) :
    ∃ v' l', 27*l'+7=2^(a+4)*v' ∧
      3^(a+3)*v'=1+2^(2+2*r)*(t+3^(a+6)*z) := by
  refine ⟨v+27*(2^(2+2*r)*z),l+2^(a+4)*(2^(2+2*r)*z),?_,?_⟩
  · rw [Nat.mul_add,Nat.mul_add (2^(a+4)) v,Nat.mul_left_comm (2^(a+4)) 27,← p]
    omega
  · rw [Nat.mul_add,q,← Nat.mul_assoc (3^(a+3)) 27,
        show 3^(a+3)*27=3^(a+6) by rw [show a+6=a+3+3 by omega,Nat.pow_add 3 (a+3)],
        Nat.mul_left_comm (3^(a+6)), Nat.mul_add (2^(2+2*r))]
    omega

theorem fase {y w n : Nat} (p : y+7=2^(3*w)*n) :
    iterar (3*w) y+7=9^w*n := by
  induction w generalizing y n with
  | zero => simpa only [iterar,Nat.mul_zero,Nat.pow_zero] using p
  | succ w ih =>
    rw [show 3*w.succ=3+3*w by omega,Nat.pow_add,Nat.mul_assoc] at p
    have e : iterar 3 y+7=2^(3*w)*(9*n) := by
      rw [Nat.mul_left_comm]
      simp only [iterar]
      rw [paso (x:=y) (12*(2^(3*w)*n)-10) (by omega),
          paso (x:=12*(2^(3*w)*n)-10) (6*(2^(3*w)*n)-5) (by omega),
          paso (x:=6*(2^(3*w)*n)-5) (9*(2^(3*w)*n)-7) (by omega)]
      omega
    rw [show 3*w.succ=3+3*w by omega,sumar,ih e,Nat.pow_succ,Nat.mul_assoc]

theorem cinco (w : Nat) : 9^w≤2^(3*w+(w+4)/5) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp
  rw [← Nat.pow_mul,Nat.mul_comm w 5,Nat.pow_mul,← Nat.pow_mul 2]
  have t := Nat.pow_le_pow_left (by decide : 9^5≤2^16) w
  rw [← Nat.pow_mul 2] at t
  exact Nat.le_trans t (Nat.pow_le_pow_right (by decide) (by omega))

theorem sale {w x n z : Nat} (a : 22≤x) (p : x+1=2^(3*w)*n)
    (q : 9^w*(9*n)=7+2^((w+4)/5+8)*z) :
    iterar (3*w+((w+4)/5+8)) (9*x+2)=z ∧ 0<z ∧ 12*(z+1)≤x := by
  have e := fase (y:=9*x+2) (w:=w) (n:=9*n) (by rw [Nat.mul_left_comm]; omega)
  have c : iterar (3*w) (9*x+2)=2^((w+4)/5+8)*z := by omega
  rw [sumar,c,dobles]
  have u := Nat.mul_le_mul_right (9*n) (cinco w)
  rw [q,Nat.add_comm (3*w),Nat.pow_add 2 ((w+4)/5) (3*w),Nat.mul_assoc (2^((w+4)/5)),
      Nat.mul_left_comm (2^(3*w)),← p] at u
  rw [Nat.add_comm ((w+4)/5) 8,Nat.pow_add,Nat.mul_assoc] at u
  have d : 256*z≤9*(x+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=(w+4)/5) (by decide : 0<2))
    rw [Nat.mul_left_comm (2^((w+4)/5)) 256]
    omega
  have nn : 0<n := by
    cases n with
    | zero => rw [Nat.mul_zero] at p; omega
    | succ => omega
  have j := Nat.le_mul_of_pos_left (9*n) (Nat.pow_pos (n:=w) (by decide : 0<9))
  have nz : 0<z := by
    cases z with
    | zero => rw [Nat.mul_zero] at q; omega
    | succ => omega
  omega

theorem ambas {k Q : Nat} (w : Nat) (im : Q%2=1) :
    ∃ u n z, 9*(k+Q*u)+2+1=2^(3*w)*n ∧ 9^w*(9*n)=7+2^((w+4)/5+8)*z := by
  obtain ⟨r,v,_,e⟩ := CosteAcceso.levantar (3*w) (9*Q) (9*k+3) (by omega)
  have g : 0<v := by
    cases v with
    | zero => rw [Nat.mul_zero] at e; omega
    | succ => omega
  have h := Nat.le_mul_of_pos_left (9*v) (Nat.pow_pos (n:=w) (by decide : 0<9))
  have impar : (9^w*(9*(9*Q)))%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod]
    simp only [show 9%2=1 by decide,Nat.one_pow,Nat.one_mul]
    omega
  obtain ⟨b,z,_,d⟩ := CosteAcceso.levantar ((w+4)/5+8) _ (9^w*(9*v)-7) impar
  refine ⟨r+2^(3*w)*b,v+9*Q*b,z,?_,?_⟩
  · rw [Nat.mul_add Q,Nat.mul_left_comm Q (2^(3*w)),Nat.mul_add 9,
        Nat.mul_add 9,Nat.mul_assoc 9 Q b,Nat.mul_add (2^(3*w)),
        Nat.mul_left_comm 9 (2^(3*w))]
    rw [Nat.mul_assoc 9 Q r] at e
    omega
  · rw [Nat.mul_add 9,Nat.mul_add (9^w),← Nat.mul_assoc 9 (9*Q),
        ← Nat.mul_assoc (9^w) (9*(9*Q)) b]
    omega

theorem simultaneo (m B : Nat) :
    ∃ k l i z, B≤k ∧ l<k ∧
      (∀ f g, CosteAcceso.Camino k (9*k+2) f g → m<f ∨ m<g) ∧
      iterar ((171*m+99)/100+12) (81*l+20)=9*k+2 ∧
      Bajo (9*k+2) (9*l+2) ∧ i≤(16*m+14)/15+14 ∧
      iterar i (81*k+20)=z ∧ 0<z ∧ 12*(z+1)≤9*k+2 ∧
      (Antes (9*k+2) → Bien k) := by
  obtain ⟨a,r,hr,lo,_,s,d⟩ := plazo m
  obtain ⟨t,v,l,_,p,q⟩ := clase a r
  let w := (m+5)/3
  let Q := 3^(r+(a+6))
  have im : Q%2=1 := by unfold Q; rw [Nat.pow_mod]; simp
  obtain ⟨u,n,z,e,g⟩ := ambas (k:=3^r*t+Q*B) w im
  let t' := t+3^(a+6)*(B+u)
  let k := 3^r*t'
  have eq : k=3^r*t+Q*B+Q*u := by
    unfold k t' Q
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.pow_add,Nat.mul_add,Nat.add_assoc]
  rw [← eq] at e
  obtain ⟨v',l',p',q'⟩ := trasladar p q (B+u)
  have c := EntradaOcho.condiciones s p' q'
  change l'<k ∧ 0<v' ∧ 12*(v'+1)≤9*k+2 at c
  have alto : 22≤9*k+2 := by omega
  have b := sale alto e g
  rw [show 9*(9*k+2)+2=81*k+20 by omega] at b
  have lim : B≤k := by
    have := Nat.le_mul_of_pos_left B (show 0<Q from Nat.pow_pos (by decide : 0<3))
    omega
  refine ⟨k,l',3*w+((w+4)/5+8),z,lim,c.1,?_,?_,?_,?_,b.1,b.2.1,b.2.2,?_⟩
  · intro i j h
    have a' : 3*w=m+3+(3*w-(m+3)) := by unfold w; omega
    have e' : 9*k+2+1=2^(m+3)*(2^(3*w-(m+3))*n) := by
      rw [e,← Nat.mul_assoc,← Nat.pow_add,← a']
    have y : 3^(r-1+1) ∣ k := by rw [show r-1+1=r by omega]; exact ⟨t',rfl⟩
    have := CosteAcceso.precio e' y lo h
    omega
  · rw [← d]; exact EntradaOcho.derecha p' q'
  · exact ⟨a+4,by rw [EntradaOcho.izquierda p']; exact c.2⟩
  · unfold w; omega
  · intro h
    apply EntradaOcho.enlace s p' q' h
    exact ⟨_,by rw [b.1]; exact b.2⟩

theorem comparaciones : (3:Nat)^171<2^272 ∧ 3^62465>2^99000 ∧ 3^615<2^975 ∧
    1000^1000>2^941*642^642*358^358 ∧ 9724*941>915*10000 ∧
    63465*100<104*1000+9724*642 ∧ 104*1000+9724*642<63500*100 := by decide +kernel

#print axioms comparaciones
#print axioms plazo
#print axioms clase
#print axioms trasladar
#print axioms sale
#print axioms ambas
#print axioms simultaneo
end PlazoOcho
