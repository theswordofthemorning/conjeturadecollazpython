/- Se puede conservar el permiso exacto de V con dos cifras binarias
   iniciales si el objetivo es par. -/
import OchoHuella
namespace DesplazarHuella
open VecinasPrefijo InversaHuellas

def Bin (b d : Nat) := ∃ r v w, b+1=2^r*v ∧ v%2=1 ∧ d=2^r*(4*w)

theorem par {b w : Nat} (p : b%2=0) : Bin b (4*w) :=
  ⟨0,b+1,w,by simp,by omega,by simp⟩

theorem permiso {b d F : Nat} (h : Bin b d) (p : FinImpar (b+d) F) :
    ∃ G, FinImpar b G ∧ F%4=G%4 := by
  obtain ⟨r,v,w,q,o,e⟩ := h
  obtain ⟨s,u,c,m,f⟩ := p
  have y : 2^r*(v+4*w)=2^s*u := by rw [Nat.mul_add,← q,← e,← c]; omega
  have rs : r=s := by
    rcases Nat.lt_trichotomy r s with t|t|t
    · obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le t
      rw [g,Nat.pow_add,Nat.pow_succ, Nat.mul_assoc,Nat.mul_assoc] at y
      have := Nat.eq_of_mul_eq_mul_left (by exact Nat.two_pow_pos _) y
      omega
    · exact t
    obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le t
    rw [g,Nat.pow_add,Nat.pow_succ, Nat.mul_assoc,Nat.mul_assoc] at y
    have := Nat.eq_of_mul_eq_mul_left (by exact Nat.two_pow_pos _) y
    omega
  subst s
  have g := Nat.eq_of_mul_eq_mul_left (by exact Nat.two_pow_pos _) y
  refine ⟨_,⟨r,v,q,o,rfl⟩,?_⟩
  rw [f,← g,Nat.mul_add,Nat.mul_left_comm _ 4]
  omega

theorem mover {b d a : Nat} (g : b>1) (h : Bin b d) (u : d%3=0)
    (p : Sube (b+d) a) :
    ∃ c e, Sube b c ∧ a=c+e ∧ Bin c e ∧ d*(c+1)≤e*(b+1) ∧
      (e=2*d ∨ 3*e=4*d ∨ 2*e=3*d) := by
  have z : d%4=0 := by
    obtain ⟨r,v,w,_,_,q⟩ := h
    rw [Nat.mul_left_comm] at q
    omega
  rcases p with p|⟨_,t,p⟩|⟨t,p⟩|⟨p,F,q,f⟩
  · refine ⟨2*b,2*d,Or.inl rfl,by omega,⟨0,2*b+1,d/2,by omega,by omega,by omega⟩,?_,by omega⟩
    · rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2,Nat.mul_assoc 2,Nat.mul_add,Nat.mul_one]
      omega
  · let c := (4*b-1)/3
    let e := 4*d/3
    have w : 3*c+1=4*b ∧ 3*e=4*d := by unfold c e; omega
    refine ⟨c,e,Or.inr (Or.inl ⟨g,by omega,w.1⟩),by omega,?_,?_,by omega⟩
    · exact ⟨1,(c+1)/2,e/8,by omega,by omega,by omega⟩
    · have s := congrArg (fun x => d*x) w.1
      have t := congrArg (fun x => x*b) w.2
      simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm d 3,Nat.mul_left_comm d 4,
        Nat.mul_assoc] at s t ⊢
      omega
  · obtain ⟨r,v,w,k,o,x⟩ := h
    cases r with
    | zero => omega
    | succ r =>
      rw [Nat.pow_succ',Nat.mul_assoc] at k x
      refine ⟨(3*b+1)/2,3*(2^r*(4*w)),Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)),
        by omega,⟨r,3*v,3*w,?_,by omega,?_⟩,?_,by omega⟩
      · rw [Nat.mul_left_comm]; omega
      · simp only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]
      · rw [show (3*b+1)/2+1=3*(2^r*v) by omega,show b+1=2*(2^r*v) by omega,x]
        rw [Nat.mul_left_comm _ 3,Nat.mul_left_comm (3*_) 2,Nat.mul_assoc 2,Nat.mul_assoc 3]
        omega
  obtain ⟨G,s,y⟩ := permiso h q
  obtain ⟨r,v,w,k,o,x⟩ := h
  refine ⟨2*b+1,2*d,Or.inr (Or.inr (Or.inr ⟨rfl,G,s,by omega⟩)),by omega,
    ⟨r+1,v,w,?_,o,?_⟩,?_,by omega⟩
  · rw [Nat.pow_succ',Nat.mul_assoc,← k]
    omega
  · rw [Nat.pow_succ',Nat.mul_assoc,← x]
  rw [show 2*b+1+1=2*(b+1) by omega,Nat.mul_left_comm,Nat.mul_assoc]
  exact Nat.le_refl _

theorem mantener {e d p : Nat} (u : 3^(p+1)∣d)
    (h : e=2*d ∨ 3*e=4*d ∨ 2*e=3*d) : 3^p∣e := by
  obtain ⟨k,rfl⟩ := u
  rw [Nat.pow_succ',Nat.mul_assoc] at h
  rcases h with h|h|h
  · exact ⟨6*k,by rw [Nat.mul_left_comm]; omega⟩
  · exact ⟨4*k,by rw [Nat.mul_left_comm]; omega⟩
  obtain ⟨t,q|q⟩ := (show ∃ t, k=2*t ∨ k=2*t+1 from ⟨k/2,by omega⟩)
  · subst k
    rw [Nat.mul_left_comm (3^p)] at h
    exact ⟨9*t,by rw [Nat.mul_left_comm]; omega⟩
  subst k
  have w : 3^p%2=1 := by rw [Nat.pow_mod]; simp
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3^p)] at h
  omega

inductive Cambio : Nat → Nat → Prop
  | fin (d : Nat) : Cambio d d
  | paso {d t e : Nat} : Cambio d t → (e=2*t ∨ 3*e=4*t ∨ 2*e=3*t) → Cambio d e

theorem camino {z b d n : Nat} (g : 1<b) (w : Camino z n (b+d))
    (h : Bin b d) (p : Nat) (u : 3^(p+n)∣d) :
    ∃ c e, Camino c n b ∧ z=c+e ∧ Bin c e ∧ 3^p∣e ∧
      d*(c+1)≤e*(b+1) ∧ 1<c ∧ Cambio d e := by
  generalize f : b+d=y at w
  induction w generalizing p with
  | fin a => exact ⟨b,d,.fin _,f.symm,h,u,Nat.le_refl _,g,.fin _⟩
  | @paso z a n y r _ ih =>
    rw [show p+(n+1)=p+1+n by omega] at u
    obtain ⟨x,t,q,rfl,v,k,l,j,ruta⟩ := ih (p+1) u f
    have v3 : t%3=0 := by
      obtain ⟨i,i'⟩ := k
      rw [Nat.pow_succ',Nat.mul_assoc] at i'
      omega
    obtain ⟨c,e,m,s,o,y',w⟩ := mover j v v3 ((inversa (by omega)).mp r)
    have r' := (inversa (by omega : 0<x)).mpr m
    refine ⟨c,e,.paso r' q,s,o,mantener k w,?_,by unfold Sube at m; omega,.paso ruta w⟩
    have z' := Nat.mul_le_mul_right (c+1) l
    have u' := Nat.mul_le_mul_right (b+1) y'
    rw [Nat.mul_assoc d,Nat.mul_comm (x+1),← Nat.mul_assoc,Nat.mul_assoc t,
        Nat.mul_comm (b+1),← Nat.mul_assoc] at z'
    rw [Nat.mul_assoc e,Nat.mul_comm (x+1),← Nat.mul_assoc] at u'
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans z' u') (by omega)

#print axioms permiso
#print axioms mover
#print axioms mantener
#print axioms camino
end DesplazarHuella
