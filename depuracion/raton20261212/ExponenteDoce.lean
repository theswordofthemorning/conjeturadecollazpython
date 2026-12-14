/- Primer plazo con dos relojes libres para el índice 12+2^s t, t impar. -/
import BloqueMersenne

namespace ExponenteDoce
open Extensiones Salidas SieteRelojes PlazoRama TresUnos PodaM

def N (s t : Nat) := 12+2^s*t
def z (s t : Nat) := 3^(188+(s-300)/2)*FijoP.Q s t
def coste (s : Nat) := if s%2=0 then 10 else 15
def objetivo (s : Nat) := if s%2=0 then 941 else 5731

theorem alto {s t : Nat} (hs : 300≤s) (ht : t%2=1) : 4*s+200≤N s t := by
  have hh : 4*s+200≤2^s := by
    induction hs with
    | refl => decide +kernel
    | @step s _ ih => rw [Nat.pow_succ]; omega
  have := Nat.le_mul_of_pos_right (2^s) (by omega : 0<t)
  unfold N
  omega

theorem rango {s t m : Nat} (hs : 300≤s) (ht : t%2=1) (hl : s≤m) (hu : m≤s+15) :
    Encuentro (N s t) m ↔ Apto m 0 14 (U (N s t)) (U (N s t+7)) := by
  have hn := alto hs ht
  rw [← comienzo]
  refine ⟨?_,basta (by omega)⟩
  rintro ⟨i,j,hi,hj,he⟩
  have hh := sincronizar (by omega : 33≤m+3) (by unfold A; omega : 128+3*(m+3-33)≤A (N s t))
    hi hj he
  subst j
  have hv := congrArg (iterar (A (N s t)+(m+3)-i)) he
  obtain ⟨h1,h2⟩ := finales (n:=N s t) (by omega) m
  rw [←sumar,←sumar,Nat.add_sub_of_le hi,h1,h2] at hv
  exact (fisica (grande (w:=0) (by omega : m+3≤2*N s t))).mp
    ⟨m+1,m+1,Nat.le_refl _,Nat.le_refl _,hv.symm⟩

theorem suma (a s t : Nat) :
    U (a+2^s*t)=U a+2^s*(9^a*FijoP.Q s t) := by
  have hh := nueve (a+2^s*t)
  rw [Nat.pow_add,FijoP.expansion,Nat.mul_add (9^a),Nat.mul_one,Nat.pow_add 2 s 3] at hh
  have hv : 9^a*(2^s*2^3*FijoP.Q s t)=8*(2^s*(9^a*FijoP.Q s t)) := by
    rw [show 2^3=8 by decide]
    ac_rfl
  rw [hv] at hh
  have := nueve a
  omega

theorem base (r : Nat) :
    iterar (300+2*r) (U 12)=2 ∧ peso (300+2*r) (U 12)=164+r ∧
    iterar (300+2*r) (U 19)=1 ∧ peso (300+2*r) (U 19)=153+r := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    obtain ⟨ha,hp,hb,hq⟩ := ih
    rw [show 300+2*(r+1)=300+2*r+2 by omega,sumar,sumar _ 2 (U 19),
      InicioTernario.peso_suma,InicioTernario.peso_suma _ 2 (U 19),ha,hp,hb,hq]
    simp only [show iterar 2 2=2 by decide,show iterar 2 1=1 by decide,
      show peso 2 2=1 by decide,show peso 2 1=1 by decide]
    exact ⟨trivial,by omega,trivial,by omega⟩

theorem aplicar (a s t : Nat) :
    iterar s (U (a+2^s*t))=iterar s (U a)+3^(peso s (U a)+2*a)*FijoP.Q s t ∧
    peso s (U (a+2^s*t))=peso s (U a) := by
  rw [suma,trasladar,Transporte.peso_correr,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
  exact ⟨rfl,rfl⟩

theorem par {s r : Nat} (he : s=300+2*r) (t k : Nat) :
    Apto (s+k) 0 14 (U (N s t)) (U (N s t+7)) ↔
    z s t%2^k ∈ candidatos k 0 3 2 1 := by
  obtain ⟨ha,hp,hb,hq⟩ := base r
  rw [←he] at ha hp hb hq
  rw [←lista]
  unfold Apto
  rw [sumar,sumar s k (U (N s t+7)),InicioTernario.peso_suma,InicioTernario.peso_suma s k (U (N s t+7)),
    show N s t+7=19+2^s*t by unfold N; omega,N,(aplicar 12 s t).1,(aplicar 19 s t).1,
    (aplicar 12 s t).2,(aplicar 19 s t).2,ha,hp,hb,hq]
  unfold z
  rw [show (s-300)/2=r by omega,show 164+r+2*12=188+r by omega,
    show 153+r+2*19=3+(188+r) by omega,Nat.pow_add 3 3,Nat.mul_assoc,
    Nat.pow_zero,Nat.one_mul]
  exact and_congr_right (fun _ => by omega)

theorem impar {s r : Nat} (he : s=301+2*r) (t k : Nat) :
    Apto (s+k) 0 14 (U (N s t)) (U (N s t+7)) ↔
    z s t%2^k ∈ candidatos k 0 4 1 2 := by
  obtain ⟨ha,hp,hb,hq⟩ := base r
  have hv : iterar s (U 12)=1 ∧ peso s (U 12)=164+r ∧
      iterar s (U 19)=2 ∧ peso s (U 19)=154+r := by
    rw [show s=300+2*r+1 by omega,sumar,sumar _ 1 (U 19),
      InicioTernario.peso_suma,InicioTernario.peso_suma _ 1 (U 19),ha,hp,hb,hq]
    simp only [show iterar 1 2=1 by decide,show iterar 1 1=2 by decide,
      show peso 1 2=0 by decide,show peso 1 1=1 by decide]
    exact ⟨trivial,by omega,trivial,by omega⟩
  obtain ⟨h1,h2,h3,h4⟩ := hv
  rw [←lista]
  unfold Apto
  rw [sumar,sumar s k (U (N s t+7)),InicioTernario.peso_suma,InicioTernario.peso_suma s k (U (N s t+7)),
    show N s t+7=19+2^s*t by unfold N; omega,N,(aplicar 12 s t).1,(aplicar 19 s t).1,
    (aplicar 12 s t).2,(aplicar 19 s t).2,h1,h2,h3,h4]
  unfold z
  rw [show (s-300)/2=r by omega,show 164+r+2*12=188+r by omega,
    show 154+r+2*19=4+(188+r) by omega,Nat.pow_add 3 4,Nat.mul_assoc,
    Nat.pow_zero,Nat.one_mul]
  exact and_congr_right (fun _ => by omega)

theorem paridad {t : Nat} (ht : t%2=1) {s : Nat} (hs : 300≤s) : z s t%2=1 := by
  have hv := FijoP.fijo (k:=1) (s:=1) (by decide) t (s-1)
  rw [show 1+(s-1)=s by omega] at hv
  have := FijoP.residuo t
  unfold z
  rw [Nat.mul_mod,Nat.pow_mod]
  simp
  omega

set_option maxHeartbeats 3000000 in
theorem tablas :
    (candidatos 9 0 3 2 1).filter (fun i => i%2==1)=[] ∧
    (candidatos 10 0 3 2 1).filter (fun i => i%2==1)=[941] ∧
    (candidatos 14 0 4 1 2).filter (fun i => i%2==1)=[] ∧
    (candidatos 15 0 4 1 2).filter (fun i => i%2==1)=[5731] := by decide +kernel

theorem filtrar {a : Nat} (ha : a%2=1) (l : List Nat) :
    a ∈ l ↔ a ∈ l.filter (fun i => i%2==1) := by simp [ha]

theorem exacto {s t : Nat} (hs : 300≤s) (ht : t%2=1) :
    ¬ Encuentro (N s t) (s+(coste s-1)) ∧
    (Encuentro (N s t) (s+coste s) ↔ z s t%2^(coste s)=objetivo s) := by
  have hv := paridad ht hs
  obtain ⟨h1,h2,h3,h4⟩ := tablas
  by_cases he : s%2=0
  · have hr : s=300+2*((s-300)/2) := by omega
    simp only [coste,objetivo,if_pos he,show 10-1=9 by decide]
    rw [rango hs ht (by omega) (by omega),rango hs ht (by omega) (by omega),par hr,par hr,
        filtrar (a:=z s t%2^9) (by omega),filtrar (a:=z s t%2^10) (by omega),h1,h2]
    simp
  have hr : s=301+2*((s-300)/2) := by omega
  simp only [coste,objetivo,if_neg he,show 15-1=14 by decide]
  rw [rango hs ht (by omega) (by omega),rango hs ht (by omega) (by omega),impar hr,impar hr,
      filtrar (a:=z s t%2^14) (by omega),filtrar (a:=z s t%2^15) (by omega),h3,h4]
  simp

#print axioms rango
#print axioms tablas
#print axioms exacto
end ExponenteDoce
