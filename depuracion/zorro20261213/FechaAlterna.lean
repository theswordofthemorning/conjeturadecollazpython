/- Fechas de las dos salidas posibles para un mismo origen. -/
import AlternasExtremas
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 8000000
attribute [local irreducible] iterar peso T

theorem desdeSuperior {f : Fila} {a z t : Nat} (c : plena f=false)
    (o : empareja (X f) (Y f) (W f) (P f))
    (e : iterar f.h (N f t)+1=2^a*(3*z))
    (b : iterar (f.h+a) (N f t)%4=0) : Salida f t a := by
  have h := unos e
  rw [←Salidas.sumar,Nat.mul_left_comm] at h
  simp only [plena,decide_eq_false_iff_not] at c
  obtain ⟨_,_,g⟩ := o
  obtain ⟨x,w⟩ := g.resolve_left (by omega)
  have r : iterar f.h (N f t)=X f+3^W f*t := (alzarNueve _ _ _).1
  rw [r,x,w,Nat.pow_succ',Nat.mul_assoc 3,Nat.mul_left_comm (2^a) 3] at e
  refine ⟨z,?_,by omega⟩
  rw [Nat.min_eq_right (by omega : Y f≤X f),Nat.min_eq_right (by omega : P f≤W f)]
  omega

theorem calendario {f : Fila} (v : revisa f=true) (u : otra f=true)
    {a z t : Nat} (e : iterar f.h (N f t)+1=2^a*(3*z)) (o : z%2=1) :
    let n := N f t
    let h := f.h+a
    if plena f then Tardia.Primera n (h+2)
    else if iterar h n%4=0 then Forzada n (M f t) (h+2) else ¬Directa n (h+2) := by
  dsimp only
  have v1 := v
  simp only [revisa,Bool.and_eq_true,decide_eq_true_eq] at v1
  obtain ⟨⟨⟨mp,ml,pp,q,b,g,r,d⟩,s⟩,j⟩ := v1
  have p : 0<N f t := by unfold N; omega
  have r0 : 0<N f f.k := by unfold N; omega
  have a1 : 2^a∣iterar f.h (N f t)+1 := ⟨_,e⟩
  have v2 := unos e
  rw [←Salidas.sumar,Nat.mul_left_comm] at v2
  have odd : 3^a*z%2=1 := by rw [Nat.mul_mod,imparTres,o]
  have par : iterar (f.h+a) (N f t)%2=0 := by omega
  have bl : f.h-peso f.h f.n≤f.h+2-min (W f) (P f) := by unfold W; omega
  have bh : 2^(f.K+1)*3^(f.h-peso f.h f.n)<3^(f.K+1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bl)) g
  have b1 : 9*2^(f.h+a+1)<3^(peso (f.h+a) (N f t)+2) := by
    rw [sumaPesos,pesoUnos a1,show peso f.h (N f t)=peso f.h f.n from (alzarNueve _ _ _).2,
        show peso f.h f.n+a+2=W f+a by unfold W; omega]
    exact creceCoste (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide)
      (Nat.min_le_left _ _))) a
  by_cases l : plena f=true
  · rw [if_pos l]
    have dos := completa u l
    have espera : ¬Uniforme f.n f.h := by
      rw [decideArbol (by omega) dos bh r]
      exact soloIdentidad r0 s
    have k := fechaUniversal (by omega) dos espera e o
    have no : ¬Directa (N f t) (f.h+a+1) := by
      intro c
      have y := (k (a+1)).mp (prolonga c (by omega))
      obtain _|⟨_,_,_,y⟩ := y
      · omega
      change 3^(peso (f.h+(a+1)) (N f t)+2)≤_ at y
      rw [←Nat.add_assoc,(ultimo (f.h+a) _).2,par,Nat.add_zero] at y
      exact Nat.not_le_of_lt b1 y
    refine ⟨?_,fun _ i v => no (prolonga v (by omega))⟩
    rw [Nat.add_assoc]
    exact (k _).mpr (Or.inl (Nat.le_refl _))
  rw [if_neg l]
  have c : plena f=false := by simpa using l
  split
  next i => exact fecha v (desdeSuperior c q e i)
  next i =>
    exact PIP.faltaPI p (parcial u c bh r s a1)
      (q:=iterar (f.h+a) (N f t)/4) (by omega) b1 (by omega)

#print axioms calendario
end RamaImpar.Extremos
