import ConstruyeSocio

/- Una subclase con socio dentro de cada elección de bits de t, sin
   imponer condición sobre la palabra de paridades posterior al padre. -/
namespace CincoClases
open Salidas Reinicios Cota
variable {x r a b k m e h n c : ℕ}

def Sirve (a b k e : ℕ) : Prop :=
  0<b ∧ b<a ∧ k≤14 ∧ 2^k ≤ 9*3^e ∧ peso k b=3+e ∧ iterar k b=3*a+1

def Grupo (r : ℕ) := r%9=0 ∨ r%9=1 ∨ r%9=3 ∨ r%9=6 ∨ r%9=7

def Cita (x : ℕ) := ∃ m, 0<m ∧ m<x ∧ ∃ k≤15, iterar k m = iterar 1 x

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem reparto : QuinceMenos.pendientes.all
    (fun r => decide (r%2=1 ∧ (r%9=0 ∨ r%9=1 ∨ r%9=3 ∨ r%9=6 ∨ r%9=7))) = true := by
  decide +kernel

theorem cinco (g : Grupo x) :
    ∃ a b k e, a<9*3^e ∧ e≤7 ∧ x%9=a%9 ∧ Sirve a b k e := by
  rcases g with h|h|h|h|h
  · exact ⟨1845,1727,11,5,by decide,by decide,h,by unfold Sirve;decide +kernel⟩
  · exact ⟨18145,15103,14,7,by decide,by decide,h,by unfold Sirve;decide +kernel⟩
  · exact ⟨273,191,9,4,by decide,by decide,h,by unfold Sirve;decide +kernel⟩
  · exact ⟨11994,9983,14,7,by decide,by decide,h,by unfold Sirve;decide +kernel⟩
  · exact ⟨592,415,9,4,by decide,by decide,h,by unfold Sirve;decide +kernel⟩

theorem elevar (t : Sirve a b k e) (hx : x%2=1) (f : x=a+9*3^e*n) : Cita x := by
  obtain ⟨hb,ha,ht,p,w,u⟩ := t
  have l := Nat.mul_le_mul_right n p
  refine ⟨b+2^k*n,by omega,by omega,k+1,by omega,?_⟩
  rw [sumar,(alzar k b n).1,u,w]
  have g : 3*a+1+3^(3+e)*n = 3*x+1 := by rw [f,pow_add];ring
  rw [g]
  simp only [iterar,T]
  split <;> split <;> omega

theorem elegir (h : Grupo x) (k : ℕ) :
    ∃ z<3^7, ∀ q, ∃ a b i e, Sirve a b i e ∧
      ∃ n, x+9*2^k*(z+3^7*q) = a+9*3^e*n := by
  obtain ⟨a,b,i,e,ha,he,eq,c⟩ := cinco h
  have hd : 9 ∣ x+9*3^e-a := by omega
  obtain ⟨d,hf⟩ := hd
  obtain ⟨z,hz⟩ := ImparesSocio.resuelve
    ((show Nat.Coprime 2 3 by decide).pow k e) (by positivity) d
  refine ⟨z%3^7,Nat.mod_lt _ (by positivity),?_⟩
  intro q
  have u : z%3^7+3^7*q ≡ z [MOD 3^7] := by
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have v := ((u.of_dvd (pow_dvd_pow 3 he)).mul_left (2^k)).add_right d
  have w := (v.dvd_iff (dvd_refl _)).mpr hz
  obtain ⟨j,hj⟩ := w
  have f : x+9*2^k*(z%3^7+3^7*q)+9*3^e = a+9*3^e*j := by
    have se : x+9*3^e = a+9*d := by omega
    rw [mul_assoc 9 (3^e),←hj]
    linarith only [se]
  have hjp : 0<j := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at f
    omega
  refine ⟨a,b,i,e,c,j-1,?_⟩
  apply Nat.add_right_cancel (m:=9*3^e)
  rw [f,add_assoc a,←Nat.mul_succ,show (j-1).succ=j by omega]

theorem uniforme (hr : r∈Raices.padres) (h c : ℕ) :
    ∃ z<2187, ∀ q, Cita (inicio r (c+2^h*(z+2187*q))) := by
  rw [Raices.padres,List.mem_toFinset] at hr
  obtain ⟨a,b⟩ : r%2=1 ∧ Grupo r :=
    by unfold Grupo; exact of_decide_eq_true (List.all_eq_true.mp reparto _ hr)
  have hv : Grupo (inicio r c) := by unfold Grupo at b ⊢; unfold inicio;omega
  obtain ⟨z,hz,p⟩ := elegir hv (16+h)
  refine ⟨z,hz,?_⟩
  intro q
  obtain ⟨u,v,i,e,t,n,f⟩ := p q
  apply elevar (n:=n) t
  · unfold inicio;omega
  · rw [←f]
    unfold inicio
    rw [pow_add]
    ring

end CincoClases
#print axioms CincoClases.cinco
#print axioms CincoClases.uniforme
